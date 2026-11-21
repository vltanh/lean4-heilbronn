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

/-! The scalar contradiction of the BC/FS route Rpmmmpmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmpmpp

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

def facts : List SFact := [Bracket.fact (7,8,1) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (7,2,4) true, Bracket.fact (6,2,1) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,8) false, Bracket.fact (6,0,9) false, Bracket.fact (6,0,4) false, Bracket.fact (4,6,9) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) true] ++ base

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
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) true hBPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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

def seeds : List Endpoint := [⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (553493/1000000)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,4,5) true (553493/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((553493/1000000))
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
    cap_seed hs (2,3,8) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,6,7⟩
def clause : Clause := [[(-1,[35, 367]), (-1,[36, 357]), (1,[37, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 5 2 3 1 7
def clause : Clause := [[(-1,[123, 57]), (-1,[137, 25]), (1,[127, 35]), (-1,[237, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(-1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (1,[135, 247]), (-1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 7 3 5 1 8
def clause : Clause := [[(1,[135, 278]), (-1,[158, 237]), (-1,[138, 257]), (-1,[358, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 8 0 3 6 7
def clause : Clause := [[(-1,[36, 278]), (-1,[367, 28]), (1,[67, 238]), (-1,[37, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 8 3 1 6 7
def clause : Clause := [[(-1,[136, 278]), (1,[167, 238]), (-1,[367, 128]), (-1,[137, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 1 7 0 2 3 5
def clause : Clause := [[(-1,[23, 157]), (-1,[235, 17]), (1,[35, 127]), (-1,[25, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (1,[235, 68]), (-1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 8 2 3 5 1
def clause : Clause := [[(1,[235, 168]), (-1,[135, 268]), (-1,[125, 368]), (-1,[123, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.supportPent (0,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.supportPent (0,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.supportPent (1,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [((249/1000),[]), (-1,[(3,8,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨0,2,3,4,5⟩
def clause : Clause := [[(-1,[23, 45]), (1,[24, 35]), (-1,[25, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (1,[346, 137]), (-1,[347, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨5,0,2,3,1⟩
def clause : Clause := [[(-1,[25, 135]), (1,[35, 125]), (-1,[15, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (1,[126, 35]), (-1,[236, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 0 5 2 3 1 8
def clause : Clause := [[(-1,[123, 58]), (-1,[138, 25]), (1,[128, 35]), (-1,[238, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(-1,[134, 268]), (-1,[148, 236]), (1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 2 7 3 4 1 8
def clause : Clause := [[(1,[134, 278]), (-1,[148, 237]), (-1,[138, 247]), (-1,[348, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 3 5 2 1 6 8
def clause : Clause := [[(-1,[126, 358]), (1,[168, 235]), (-1,[268, 135]), (-1,[128, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 3 1 0 2 5 7
def clause : Clause := [[(-1,[25, 137]), (-1,[257, 13]), (-1,[57, 123]), (1,[27, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (-1,[467, 123]), (1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(1,[246, 138]), (-1,[468, 123]), (-1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 5 6 3 4 1 8
def clause : Clause := [[(1,[134, 568]), (-1,[148, 356]), (-1,[138, 456]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 5 7 4 1 6 8
def clause : Clause := [[(1,[146, 578]), (-1,[168, 457]), (-1,[468, 157]), (-1,[148, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [[(1,[23]), (1,[13]), (-1,[12]), (-1,[123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,3,8) 6
def clause : Clause := [[(1,[238]), (-1,[236]), (-1,[368]), (-1,[268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨3,2,1,6,7⟩
def clause : Clause := [[(-1,[123, 367]), (1,[236, 137]), (-1,[237, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨4,2,1,6,8⟩
def clause : Clause := [[(-1,[124, 468]), (-1,[246, 148]), (1,[248, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 0 5 3 4 1 8
def clause : Clause := [[(1,[134, 58]), (-1,[148, 35]), (-1,[138, 45]), (-1,[348, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 1 6 3 4 5 8
def clause : Clause := [[(-1,[345, 168]), (-1,[458, 136]), (1,[358, 146]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [[(1,[23]), (1,[35]), (-1,[25]), (-1,[235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (2,3,6,8)
def clause : Clause := [[(-1,[236]), (-1,[268]), (1,[238]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨3,1,6,7,8⟩
def clause : Clause := [[(-1,[136, 378]), (1,[137, 368]), (-1,[138, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨5,0,2,3,4⟩
def clause : Clause := [[(-1,[25, 345]), (1,[35, 245]), (-1,[45, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (1,[14, 137]), (-1,[17, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(-1,[123, 156]), (-1,[125, 136]), (1,[126, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨6,2,5,1,8⟩
def clause : Clause := [[(1,[256, 168]), (-1,[126, 568]), (-1,[268, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨6,3,5,1,7⟩
def clause : Clause := [[(1,[356, 167]), (-1,[136, 567]), (-1,[367, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨6,4,5,1,8⟩
def clause : Clause := [[(-1,[456, 168]), (1,[146, 568]), (-1,[468, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 0 5 2 3 4 1
def clause : Clause := [[(-1,[234, 15]), (-1,[134, 25]), (1,[124, 35]), (-1,[123, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 2 8 3 4 5 1
def clause : Clause := [[(-1,[345, 128]), (-1,[145, 238]), (-1,[135, 248]), (1,[134, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [[(1,[256, 138]), (-1,[568, 123]), (-1,[268, 135]), (-1,[258, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 3 7 2 1 6 8
def clause : Clause := [[(-1,[126, 378]), (1,[168, 237]), (-1,[268, 137]), (-1,[128, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 4 1 0 3 7 8
def clause : Clause := [[(-1,[37, 148]), (-1,[378, 14]), (1,[78, 134]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 4 1 2 3 5 8
def clause : Clause := [[(-1,[235, 148]), (-1,[358, 124]), (1,[258, 134]), (-1,[238, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (3,4,1,8)
def clause : Clause := [[(1,[134]), (-1,[138]), (1,[348]), (-1,[148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨2,0,3,5,8⟩
def clause : Clause := [[(-1,[23, 258]), (-1,[25, 238]), (1,[28, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨2,3,4,5,1⟩
def clause : Clause := [[(-1,[234, 125]), (1,[235, 124]), (-1,[123, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨1,3,4,5,8⟩
def clause : Clause := [[(1,[134, 158]), (-1,[135, 148]), (-1,[138, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(1,[134, 178]), (-1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (1,[256, 146]), (-1,[126, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨6,2,4,5,8⟩
def clause : Clause := [[(1,[246, 568]), (-1,[256, 468]), (-1,[268, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(-1,[246, 167]), (-1,[126, 467]), (1,[267, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨6,2,4,1,8⟩
def clause : Clause := [[(1,[246, 168]), (-1,[126, 468]), (-1,[268, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨6,2,4,7,8⟩
def clause : Clause := [[(1,[246, 678]), (-1,[267, 468]), (-1,[268, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨6,3,1,7,8⟩
def clause : Clause := [[(-1,[136, 678]), (-1,[367, 168]), (1,[368, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨6,4,1,7,8⟩
def clause : Clause := [[(1,[146, 678]), (-1,[467, 168]), (-1,[468, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨7,3,5,1,6⟩
def clause : Clause := [[(1,[357, 167]), (-1,[137, 567]), (-1,[367, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨7,5,1,6,8⟩
def clause : Clause := [[(-1,[157, 678]), (-1,[567, 178]), (1,[578, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 2 6 0 3 4 8
def clause : Clause := [[(-1,[34, 268]), (-1,[348, 26]), (-1,[48, 236]), (1,[38, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (-1,[135, 246]), (1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 2 6 3 4 5 7
def clause : Clause := [[(-1,[345, 267]), (-1,[457, 236]), (-1,[357, 246]), (1,[347, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(-1,[345, 268]), (-1,[458, 236]), (1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 2 6 3 4 1 7
def clause : Clause := [[(1,[134, 267]), (-1,[147, 236]), (-1,[137, 246]), (-1,[347, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 2 6 3 4 7 8
def clause : Clause := [[(-1,[347, 268]), (-1,[478, 236]), (1,[378, 246]), (-1,[348, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 2 6 3 5 1 8
def clause : Clause := [[(-1,[135, 268]), (-1,[158, 236]), (1,[138, 256]), (-1,[358, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 2 6 3 1 7 8
def clause : Clause := [[(-1,[137, 268]), (-1,[178, 236]), (-1,[378, 126]), (1,[138, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 2 7 4 5 1 8
def clause : Clause := [[(-1,[145, 278]), (1,[158, 247]), (-1,[148, 257]), (-1,[458, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 3 5 0 2 6 8
def clause : Clause := [[(-1,[26, 358]), (-1,[268, 35]), (1,[68, 235]), (-1,[28, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 3 5 2 6 7 8
def clause : Clause := [[(-1,[267, 358]), (1,[678, 235]), (-1,[278, 356]), (-1,[268, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 3 1 2 4 5 8
def clause : Clause := [[(-1,[245, 138]), (-1,[458, 123]), (1,[258, 134]), (-1,[248, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 3 1 2 4 7 8
def clause : Clause := [[(-1,[247, 138]), (-1,[478, 123]), (1,[278, 134]), (-1,[248, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 3 1 2 6 7 8
def clause : Clause := [[(1,[267, 138]), (-1,[678, 123]), (-1,[278, 136]), (-1,[268, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.six 3 7 2 4 1 6
def clause : Clause := [[(-1,[124, 367]), (1,[146, 237]), (-1,[126, 347]), (-1,[246, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.six 4 7 3 5 1 8
def clause : Clause := [[(-1,[135, 478]), (1,[158, 347]), (-1,[138, 457]), (-1,[358, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.six 5 7 2 3 1 8
def clause : Clause := [[(-1,[123, 578]), (-1,[138, 257]), (1,[128, 357]), (-1,[238, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(1,[134, 578]), (-1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.six 5 8 2 3 4 7
def clause : Clause := [[(-1,[234, 578]), (1,[347, 258]), (-1,[247, 358]), (-1,[237, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.six 5 8 2 3 6 7
def clause : Clause := [[(-1,[236, 578]), (-1,[367, 258]), (-1,[267, 358]), (1,[237, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.six 5 8 2 4 1 6
def clause : Clause := [[(-1,[124, 568]), (1,[146, 258]), (-1,[126, 458]), (-1,[246, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.six 5 8 4 1 6 7
def clause : Clause := [[(-1,[146, 578]), (-1,[167, 458]), (1,[467, 158]), (-1,[147, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.six 1 7 0 5 6 8
def clause : Clause := [[(-1,[56, 178]), (-1,[568, 17]), (-1,[68, 157]), (1,[58, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.six 6 7 3 4 1 8
def clause : Clause := [[(1,[134, 678]), (-1,[148, 367]), (-1,[138, 467]), (-1,[348, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.six 6 8 2 3 1 7
def clause : Clause := [[(-1,[123, 678]), (-1,[137, 268]), (-1,[127, 368]), (1,[237, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(-1,[245]), (1,[256]), (-1,[246]), (1,[456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.affine (2,4,5,8)
def clause : Clause := [[(1,[245]), (-1,[258]), (1,[248]), (-1,[458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(1,[246]), (-1,[268]), (-1,[248]), (1,[468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C159

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C37.terms (by simpa [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C38.terms (by simpa [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C39.terms (by
      have h := p.upper_area.1
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C40.terms (by
      have h := p.upper_area.2
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C41.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 2) (by decide) hO
      change sarea (W 3) (W 8) (W 4) < 249/1000 at hcap
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C44.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel false (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel false (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel false (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel false (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel true (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [12, 55, 35], ⟨37, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [69, 57, 66, 63, 15], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [70, 56, 68, 61, 14], ⟨28, true, (29603/250000)⟩⟩, ⟨.polynomial 3, [71, 49, 68, 54, 18], ⟨123, true, (11851/125000)⟩⟩, ⟨.polynomial 4, [0, 48, 51, 50, 14], ⟨128, true, (7711/40000)⟩⟩, ⟨.polynomial 5, [73, 41, 3, 55, 17], ⟨123, true, (107401/1000000)⟩⟩, ⟨.polynomial 6, [74, 40, 68, 53, 17], ⟨235, true, (351427/1000000)⟩⟩, ⟨.polynomial 7, [69, 44, 66, 47, 20], ⟨358, true, (117951/1000000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (117951/1000000)⟩, ⟨235, true, (351427/1000000)⟩, ⟨123, true, (107401/1000000)⟩, ⟨128, true, (7711/40000)⟩, ⟨123, true, (11851/125000)⟩, ⟨28, true, (29603/250000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨37, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [70, 38, 69, 43, 7], ⟨356, true, (105997/1000000)⟩⟩, ⟨.polynomial 9, [72, 34, 67, 46, 15], ⟨48, true, (93757/1000000)⟩⟩, ⟨.polynomial 10, [49, 35, 47, 38, 16], ⟨148, true, (11819/100000)⟩⟩, ⟨.polynomial 11, [73, 53, 66, 4, 25], ⟨357, true, (28181/200000)⟩⟩, ⟨.polynomial 12, [10, 32, 64, 48, 14], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 13, [7, 68, 45, 79, 61, 0, 25], ⟨127, true, (13453/100000)⟩⟩, ⟨.polynomial 14, [76, 55, 6, 78, 68, 63, 25], ⟨256, true, (176271/1000000)⟩⟩, ⟨.polynomial 15, [55, 1, 43, 63, 54, 57, 20], ⟨247, true, (76399/500000)⟩⟩]
def state1 : List Endpoint := [⟨247, true, (76399/500000)⟩, ⟨256, true, (176271/1000000)⟩, ⟨127, true, (13453/100000)⟩, ⟨15, true, (21567/200000)⟩, ⟨357, true, (28181/200000)⟩, ⟨148, true, (11819/100000)⟩, ⟨48, true, (93757/1000000)⟩, ⟨356, true, (105997/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [37, 64, 47, 58, 8, 2, 21], ⟨278, true, (34129/250000)⟩⟩, ⟨.polynomial 17, [78, 0, 47, 14, 77, 58, 25], ⟨67, true, (114569/1000000)⟩⟩, ⟨.polynomial 18, [51, 1, 48, 13, 50, 59, 26], ⟨167, true, (65263/500000)⟩⟩, ⟨.polynomial 19, [76, 7, 43, 81, 72, 59, 24], ⟨47, true, (101691/1000000)⟩⟩, ⟨.polynomial 20, [86, 44, 62, 77, 75, 66, 21], ⟨27, true, (128681/1000000)⟩⟩, ⟨.polynomial 21, [89, 48, 83, 66, 87, 59, 30], ⟨46, true, (131659/1000000)⟩⟩, ⟨.polynomial 22, [90, 44, 15, 75, 88, 54, 34], ⟨127, true, (27193/200000)⟩⟩, ⟨.polynomial 23, [91, 42, 85, 64, 89, 52, 32], ⟨68, true, (131659/1000000)⟩⟩]
def state2 : List Endpoint := [⟨68, true, (131659/1000000)⟩, ⟨127, true, (27193/200000)⟩, ⟨46, true, (131659/1000000)⟩, ⟨27, true, (128681/1000000)⟩, ⟨47, true, (101691/1000000)⟩, ⟨167, true, (65263/500000)⟩, ⟨67, true, (114569/1000000)⟩, ⟨278, true, (34129/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [64, 0, 82, 53, 86, 47, 37], ⟨568, true, (7949/62500)⟩⟩, ⟨.polynomial 25, [61, 66, 68, 54, 19, 0, 34], ⟨168, true, (138313/1000000)⟩⟩, ⟨.polynomial 26, [5, 81, 68], ⟨25, true, (314681/1000000)⟩⟩, ⟨.polynomial 27, [88, 5, 65], ⟨34, true, (317659/1000000)⟩⟩, ⟨.polynomial 28, [89, 10, 58], ⟨37, true, (300569/1000000)⟩⟩, ⟨.polynomial 29, [9, 84, 55], ⟨45, true, (287691/1000000)⟩⟩, ⟨.polynomial 30, [79, 15, 21], ⟨235, true, (93817/250000)⟩⟩, ⟨.polynomial 31, [73, 8, 53], ⟨125, true, (64393/200000)⟩⟩]
def state3 : List Endpoint := [⟨125, true, (64393/200000)⟩, ⟨235, true, (93817/250000)⟩, ⟨45, true, (287691/1000000)⟩, ⟨37, true, (300569/1000000)⟩, ⟨34, true, (317659/1000000)⟩, ⟨25, true, (314681/1000000)⟩, ⟨168, true, (138313/1000000)⟩, ⟨568, true, (7949/62500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨125, true, (64393/200000)⟩, ⟨235, true, (93817/250000)⟩, ⟨45, true, (287691/1000000)⟩, ⟨37, true, (300569/1000000)⟩, ⟨34, true, (317659/1000000)⟩, ⟨25, true, (314681/1000000)⟩, ⟨168, true, (138313/1000000)⟩, ⟨68, true, (131659/1000000)⟩, ⟨127, true, (27193/200000)⟩, ⟨27, true, (128681/1000000)⟩, ⟨47, true, (101691/1000000)⟩, ⟨167, true, (65263/500000)⟩, ⟨67, true, (114569/1000000)⟩, ⟨247, true, (76399/500000)⟩, ⟨256, true, (176271/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨148, true, (11819/100000)⟩, ⟨48, true, (93757/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 16, 17, 19, 21, 22, 32, 33, 34, 35, 36, 37, 39, 40, 41, 43, 44, 46, 48, 49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62, 65, 68, 69, 71, 72, 73, 74, 77, 78, 79, 81, 83, 84, 87, 93, 94, 97, 99, 100] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [42, 41, 11], ⟨137, true, (158263/500000)⟩⟩, ⟨.polynomial 33, [43, 41, 7], ⟨138, true, (324313/1000000)⟩⟩, ⟨.polynomial 34, [59, 29], ⟨58, true, (303527/1000000)⟩⟩, ⟨.polynomial 35, [6, 30], ⟨78, true, (2054/15625)⟩⟩, ⟨.polynomial 36, [3, 25], ⟨178, true, (103033/1000000)⟩⟩, ⟨.polynomial 37, [58], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 38, [21], ⟨13, true, (21567/200000)⟩⟩, ⟨.polynomial 39, [46], ⟨134, false, (721/1000)⟩⟩]
def state4 : List Endpoint := [⟨134, false, (721/1000)⟩, ⟨13, true, (21567/200000)⟩, ⟨123, true, (279/1000)⟩, ⟨178, true, (103033/1000000)⟩, ⟨78, true, (2054/15625)⟩, ⟨58, true, (303527/1000000)⟩, ⟨138, true, (324313/1000000)⟩, ⟨137, true, (158263/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [51], ⟨345, false, (153/500)⟩⟩, ⟨.polynomial 41, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 42, [], ⟨348, false, (249/1000)⟩⟩, ⟨.polynomial 43, [], ⟨459, false, (249/1000)⟩⟩, ⟨.polynomial 44, [], ⟨159, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [42, 61, 68, 22, 73, 41], ⟨37, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [43, 62, 69, 23, 18, 67, 60], ⟨347, true, (21329/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [44, 63, 70, 24, 72, 16], ⟨357, true, (72059/500000)⟩⟩]
def state5 : List Endpoint := [⟨357, true, (72059/500000)⟩, ⟨347, true, (21329/125000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [45, 64, 71, 25, 9, 10, 39], ⟨137, false, (147021/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [45, 1, 72, 20, 34, 61, 54], ⟨478, true, (23281/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [4, 59, 30, 74, 75, 2], ⟨356, true, (62089/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [46, 59, 26, 75, 21, 65, 56], ⟨456, true, (26287/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [45, 60, 67, 72, 79, 24, 37], ⟨46, true, (156159/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [46, 61, 68, 73, 26, 78, 18], ⟨56, true, (389707/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [47, 62, 69, 74, 31, 25, 18], ⟨67, true, (2077/12500)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [48, 63, 70, 75, 73, 68, 39], ⟨146, true, (24961/100000)⟩⟩]
def state6 : List Endpoint := [⟨146, true, (24961/100000)⟩, ⟨67, true, (2077/12500)⟩, ⟨56, true, (389707/1000000)⟩, ⟨46, true, (156159/1000000)⟩, ⟨456, true, (26287/200000)⟩, ⟨356, true, (62089/500000)⟩, ⟨478, true, (23281/250000)⟩, ⟨137, false, (147021/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [49, 64, 71, 76, 37, 9, 6], ⟨467, true, (383/3125)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,1, false⟩, [50, 65, 72, 77, 25, 68, 59], ⟨156, true, (377269/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [51, 66, 73, 78, 74, 10, 58], ⟨567, true, (3249/31250)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [52, 67, 74, 79, 35, 26, 22], ⟨167, true, (15591/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [52, 63, 36, 76, 81, 74, 73], ⟨347, true, (87103/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [52, 3, 71, 10, 89, 34, 87], ⟨26, true, (116521/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [53, 4, 72, 11, 24, 30], ⟨126, true, (154251/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [54, 66, 30, 15, 91, 36, 89], ⟨27, true, (34611/200000)⟩⟩]
def state7 : List Endpoint := [⟨27, true, (34611/200000)⟩, ⟨126, true, (154251/1000000)⟩, ⟨26, true, (116521/1000000)⟩, ⟨347, true, (87103/500000)⟩, ⟨167, true, (15591/100000)⟩, ⟨567, true, (3249/31250)⟩, ⟨156, true, (377269/1000000)⟩, ⟨467, true, (383/3125)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [55, 67, 31, 16, 76, 69, 48], ⟨478, true, (97141/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [16, 5, 74, 75, 78, 4], ⟨346, true, (47333/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [17, 6, 75, 76, 77, 18], ⟨356, true, (6627/50000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [18, 7, 76, 77, 27, 71], ⟨146, false, (95651/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [19, 8, 77, 78, 80, 52, 3], ⟨468, true, (48819/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [56, 72, 73, 75, 86, 51, 6], ⟨267, true, (116351/1000000)⟩⟩, ⟨.polynomial 45, [95, 65], ⟨58, true, (24029/62500)⟩⟩, ⟨.polynomial 46, [7, 94, 87], ⟨25, true, (71811/200000)⟩⟩]
def state8 : List Endpoint := [⟨25, true, (71811/200000)⟩, ⟨58, true, (24029/62500)⟩, ⟨267, true, (116351/1000000)⟩, ⟨468, true, (48819/500000)⟩, ⟨146, false, (95651/200000)⟩, ⟨356, true, (6627/50000)⟩, ⟨346, true, (47333/500000)⟩, ⟨478, true, (97141/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨25, true, (71811/200000)⟩, ⟨58, true, (24029/62500)⟩, ⟨267, true, (116351/1000000)⟩, ⟨468, true, (48819/500000)⟩, ⟨146, false, (95651/200000)⟩, ⟨356, true, (6627/50000)⟩, ⟨346, true, (47333/500000)⟩, ⟨26, true, (116521/1000000)⟩, ⟨347, true, (87103/500000)⟩, ⟨167, true, (15591/100000)⟩, ⟨567, true, (3249/31250)⟩, ⟨156, true, (377269/1000000)⟩, ⟨467, true, (383/3125)⟩, ⟨146, true, (24961/100000)⟩, ⟨67, true, (2077/12500)⟩, ⟨56, true, (389707/1000000)⟩, ⟨46, true, (156159/1000000)⟩, ⟨456, true, (26287/200000)⟩, ⟨137, false, (147021/250000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨138, true, (324313/1000000)⟩, ⟨45, true, (287691/1000000)⟩, ⟨47, true, (101691/1000000)⟩, ⟨256, true, (176271/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 27, 28, 29, 30, 31, 32, 34, 38, 42, 50, 54, 55, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 100] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [64, 16, 6], ⟨34, true, (13753/40000)⟩⟩, ⟨.polynomial 48, [65, 15, 52], ⟨37, true, (2201/6250)⟩⟩, ⟨.polynomial 49, [63, 60, 8], ⟨234, true, (140333/500000)⟩⟩, ⟨.polynomial 50, [64, 32, 8], ⟨235, true, (401811/1000000)⟩⟩, ⟨.polynomial 51, [65, 6, 55], ⟨237, true, (302351/1000000)⟩⟩, ⟨.polynomial 52, [11, 57, 18], ⟨134, true, (109319/250000)⟩⟩, ⟨.polynomial 53, [58, 57, 15], ⟨137, true, (34191/100000)⟩⟩, ⟨.polynomial 54, [74, 34, 7, 6, 47], ⟨24, true, (42843/250000)⟩⟩]
def state9 : List Endpoint := [⟨24, true, (42843/250000)⟩, ⟨137, true, (34191/100000)⟩, ⟨134, true, (109319/250000)⟩, ⟨237, true, (302351/1000000)⟩, ⟨235, true, (401811/1000000)⟩, ⟨234, true, (140333/500000)⟩, ⟨37, true, (2201/6250)⟩, ⟨34, true, (13753/40000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 55, [63, 34, 62, 61, 32], ⟨358, true, (145071/1000000)⟩⟩, ⟨.polynomial 56, [3, 60, 17, 61, 27], ⟨346, true, (967/10000)⟩⟩, ⟨.polynomial 9, [9, 57, 37, 64, 33], ⟨48, true, (191931/1000000)⟩⟩, ⟨.polynomial 57, [8, 60, 70, 66, 35], ⟨245, true, (181309/1000000)⟩⟩, ⟨.polynomial 58, [9, 59, 0, 66, 35], ⟨248, true, (35101/250000)⟩⟩, ⟨.polynomial 10, [7, 60, 67, 62, 36], ⟨148, true, (217691/1000000)⟩⟩, ⟨.polynomial 59, [14, 67, 44, 10, 54], ⟨125, true, (333731/1000000)⟩⟩, ⟨.polynomial 60, [68, 62, 6, 64, 46], ⟨345, true, (125119/1000000)⟩⟩]
def state10 : List Endpoint := [⟨345, true, (125119/1000000)⟩, ⟨125, true, (333731/1000000)⟩, ⟨148, true, (217691/1000000)⟩, ⟨248, true, (35101/250000)⟩, ⟨245, true, (181309/1000000)⟩, ⟨48, true, (191931/1000000)⟩, ⟨346, true, (967/10000)⟩, ⟨358, true, (145071/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 61, [82, 69, 46, 41, 52], ⟨13, true, (113031/1000000)⟩⟩, ⟨.polynomial 12, [0, 61, 79, 70, 49], ⟨15, true, (108773/1000000)⟩⟩, ⟨.polynomial 62, [43, 33, 70, 18, 79, 0, 58], ⟨126, true, (173687/1000000)⟩⟩, ⟨.polynomial 13, [44, 82, 12, 19, 14, 1, 59], ⟨127, true, (51797/250000)⟩⟩, ⟨.polynomial 63, [45, 21, 46, 20, 80, 2, 60], ⟨128, true, (144929/500000)⟩⟩, ⟨.polynomial 64, [68, 19, 12, 49, 75, 84, 44], ⟨78, true, (11469/62500)⟩⟩, ⟨.polynomial 14, [87, 78, 13, 29, 23, 83, 61], ⟨256, true, (203621/1000000)⟩⟩, ⟨.polynomial 65, [17, 79, 9, 84, 77, 4, 56], ⟨246, true, (13961/125000)⟩⟩]
def state11 : List Endpoint := [⟨246, true, (13961/125000)⟩, ⟨256, true, (203621/1000000)⟩, ⟨78, true, (11469/62500)⟩, ⟨128, true, (144929/500000)⟩, ⟨127, true, (51797/250000)⟩, ⟨126, true, (173687/1000000)⟩, ⟨15, true, (108773/1000000)⟩, ⟨13, true, (113031/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 15, [8, 4, 73, 19, 18, 81, 59], ⟨247, true, (34443/200000)⟩⟩, ⟨.polynomial 66, [11, 20, 51, 0, 79, 5, 49], ⟨278, true, (195477/1000000)⟩⟩, ⟨.polynomial 18, [78, 0, 77, 5, 19, 82, 63], ⟨167, true, (177509/1000000)⟩⟩, ⟨.polynomial 67, [8, 18, 83, 80, 6, 32, 65], ⟨168, true, (170197/1000000)⟩⟩, ⟨.polynomial 68, [28, 21, 85, 11, 91, 53, 63], ⟨27, true, (181659/1000000)⟩⟩, ⟨.polynomial 69, [5, 22, 41, 54, 4, 81, 53], ⟨267, true, (122603/1000000)⟩⟩, ⟨.polynomial 70, [33, 55, 86, 24, 17, 82, 63], ⟨246, true, (5867/50000)⟩⟩, ⟨.polynomial 21, [98, 48, 96, 0, 31, 21, 69], ⟨46, true, (170491/1000000)⟩⟩]
def state12 : List Endpoint := [⟨46, true, (170491/1000000)⟩, ⟨246, true, (5867/50000)⟩, ⟨267, true, (122603/1000000)⟩, ⟨27, true, (181659/1000000)⟩, ⟨168, true, (170197/1000000)⟩, ⟨167, true, (177509/1000000)⟩, ⟨278, true, (195477/1000000)⟩, ⟨247, true, (34443/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 71, [97, 78, 14, 40, 15, 80, 67], ⟨47, true, (6703/62500)⟩⟩, ⟨.polynomial 72, [19, 38, 59, 50, 87, 44, 57], ⟨568, true, (147801/1000000)⟩⟩, ⟨.polynomial 73, [6, 82, 37, 79, 20, 44, 38], ⟨578, true, (49703/500000)⟩⟩, ⟨.polynomial 74, [82, 28, 26, 81, 89, 80, 58], ⟨178, true, (44067/250000)⟩⟩, ⟨.polynomial 23, [103, 2, 101, 92, 36, 86, 74], ⟨68, true, (29663/200000)⟩⟩, ⟨.polynomial 25, [90, 93, 22, 87, 62, 3, 75], ⟨168, true, (2839/15625)⟩⟩, ⟨.polynomial 75, [60, 104, 63], ⟨13, true, (123/1000)⟩⟩, ⟨.polynomial 26, [10, 102, 96], ⟨25, true, (367659/1000000)⟩⟩]
def state13 : List Endpoint := [⟨25, true, (367659/1000000)⟩, ⟨13, true, (123/1000)⟩, ⟨168, true, (2839/15625)⟩, ⟨68, true, (29663/200000)⟩, ⟨178, true, (44067/250000)⟩, ⟨578, true, (49703/500000)⟩, ⟨568, true, (147801/1000000)⟩, ⟨47, true, (6703/62500)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨25, true, (367659/1000000)⟩, ⟨13, true, (123/1000)⟩, ⟨168, true, (2839/15625)⟩, ⟨68, true, (29663/200000)⟩, ⟨178, true, (44067/250000)⟩, ⟨578, true, (49703/500000)⟩, ⟨47, true, (6703/62500)⟩, ⟨46, true, (170491/1000000)⟩, ⟨246, true, (5867/50000)⟩, ⟨267, true, (122603/1000000)⟩, ⟨27, true, (181659/1000000)⟩, ⟨167, true, (177509/1000000)⟩, ⟨256, true, (203621/1000000)⟩, ⟨78, true, (11469/62500)⟩, ⟨127, true, (51797/250000)⟩, ⟨345, true, (125119/1000000)⟩, ⟨148, true, (217691/1000000)⟩, ⟨48, true, (191931/1000000)⟩, ⟨346, true, (967/10000)⟩, ⟨24, true, (42843/250000)⟩, ⟨37, true, (2201/6250)⟩, ⟨58, true, (24029/62500)⟩, ⟨356, true, (6627/50000)⟩, ⟨146, true, (24961/100000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 17, 18, 20, 24, 26, 29, 30, 32, 38, 41, 45, 53, 59, 60, 61, 62, 63, 64, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 99, 101, 102, 103, 104, 105, 106, 107] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 27, [59, 7, 18], ⟨34, true, (360191/1000000)⟩⟩, ⟨.polynomial 29, [7, 59, 47], ⟨45, true, (4582/15625)⟩⟩, ⟨.polynomial 76, [58, 10, 20], ⟨234, true, (1919/6250)⟩⟩, ⟨.polynomial 30, [59, 15, 25], ⟨235, true, (429161/1000000)⟩⟩, ⟨.polynomial 77, [60, 13, 53], ⟨237, true, (308603/1000000)⟩⟩, ⟨.polynomial 31, [59, 19, 48], ⟨125, true, (98297/250000)⟩⟩, ⟨.polynomial 78, [24, 56, 29], ⟨134, true, (43931/100000)⟩⟩, ⟨.polynomial 32, [57, 56, 18], ⟨137, true, (363509/1000000)⟩⟩]
def state14 : List Endpoint := [⟨137, true, (363509/1000000)⟩, ⟨134, true, (43931/100000)⟩, ⟨125, true, (98297/250000)⟩, ⟨237, true, (308603/1000000)⟩, ⟨235, true, (429161/1000000)⟩, ⟨234, true, (1919/6250)⟩, ⟨45, true, (4582/15625)⟩, ⟨34, true, (360191/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 33, [58, 56, 10], ⟨138, true, (22981/62500)⟩⟩, ⟨.polynomial 79, [52, 14, 13], ⟨158, true, (184337/500000)⟩⟩, ⟨.polynomial 37, [7], ⟨123, true, (1919/6250)⟩⟩, ⟨.polynomial 39, [4], ⟨145, false, (56069/100000)⟩⟩, ⟨.polynomial 40, [27], ⟨135, false, (874881/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [52, 67, 71, 23, 12, 10, 28], ⟨347, true, (90661/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [53, 68, 72, 24, 74, 10], ⟨357, true, (75691/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [54, 69, 73, 25, 16, 4, 2], ⟨137, false, (290541/500000)⟩⟩]
def state15 : List Endpoint := [⟨137, false, (290541/500000)⟩, ⟨357, true, (75691/500000)⟩, ⟨347, true, (90661/500000)⟩, ⟨135, false, (874881/1000000)⟩, ⟨145, false, (56069/100000)⟩, ⟨123, true, (1919/6250)⟩, ⟨158, true, (184337/500000)⟩, ⟨138, true, (22981/62500)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [53, 64, 19, 75, 14, 31, 61], ⟨456, true, (133631/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [52, 65, 70, 73, 36, 16, 34], ⟨46, true, (2163/10000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [53, 66, 71, 74, 18, 78, 39], ⟨56, true, (441291/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [54, 67, 72, 75, 29, 39, 32], ⟨67, true, (2733/12500)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [55, 68, 73, 76, 75, 13, 36], ⟨146, true, (61921/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,1, false⟩, [56, 69, 74, 77, 15, 72, 11], ⟨156, true, (221871/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [57, 70, 75, 78, 76, 7, 27], ⟨567, true, (53451/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [58, 71, 76, 79, 37, 15, 27], ⟨167, true, (5577/25000)⟩⟩]
def state16 : List Endpoint := [⟨167, true, (5577/25000)⟩, ⟨567, true, (53451/500000)⟩, ⟨156, true, (221871/500000)⟩, ⟨146, true, (61921/200000)⟩, ⟨67, true, (2733/12500)⟩, ⟨56, true, (441291/1000000)⟩, ⟨46, true, (2163/10000)⟩, ⟨456, true, (133631/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [58, 67, 38, 78, 32, 7, 3], ⟨467, true, (142729/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [12, 3, 75, 47, 87, 25, 86], ⟨26, true, (30549/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [13, 4, 76, 48, 15, 20], ⟨126, true, (197527/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [14, 70, 19, 12, 89, 27, 88], ⟨27, true, (207119/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [15, 71, 20, 13, 80, 73, 44], ⟨478, true, (4583/40000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [13, 5, 78, 79, 18, 24], ⟨236, true, (98531/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [14, 6, 79, 80, 23, 16], ⟨346, true, (99329/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [15, 7, 80, 81, 82, 16], ⟨356, true, (1353/10000)⟩⟩]
def state17 : List Endpoint := [⟨356, true, (1353/10000)⟩, ⟨346, true, (99329/1000000)⟩, ⟨236, true, (98531/1000000)⟩, ⟨478, true, (4583/40000)⟩, ⟨27, true, (207119/1000000)⟩, ⟨126, true, (197527/1000000)⟩, ⟨26, true, (30549/250000)⟩, ⟨467, true, (142729/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [16, 8, 81, 82, 47, 79, 78], ⟨456, true, (135099/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [17, 9, 82, 83, 62, 77], ⟨146, false, (475329/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [18, 10, 83, 84, 86, 50, 5], ⟨468, true, (116409/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [23, 78, 79, 81, 43, 47, 8], ⟨267, true, (144951/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,9, true⟩, [24, 79, 80, 82, 61, 60], ⟨579, false, (2077/10000)⟩⟩, ⟨.polynomial 46, [9, 95, 91], ⟨25, true, (393119/1000000)⟩⟩, ⟨.polynomial 47, [97, 20, 7], ⟨34, true, (408629/1000000)⟩⟩, ⟨.polynomial 48, [98, 19, 88], ⟨37, true, (2529/6250)⟩⟩]
def state18 : List Endpoint := [⟨37, true, (2529/6250)⟩, ⟨34, true, (408629/1000000)⟩, ⟨25, true, (393119/1000000)⟩, ⟨579, false, (2077/10000)⟩, ⟨267, true, (144951/1000000)⟩, ⟨468, true, (116409/1000000)⟩, ⟨146, false, (475329/1000000)⟩, ⟨456, true, (135099/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨37, true, (2529/6250)⟩, ⟨34, true, (408629/1000000)⟩, ⟨25, true, (393119/1000000)⟩, ⟨579, false, (2077/10000)⟩, ⟨267, true, (144951/1000000)⟩, ⟨468, true, (116409/1000000)⟩, ⟨146, false, (475329/1000000)⟩, ⟨456, true, (135099/1000000)⟩, ⟨356, true, (1353/10000)⟩, ⟨346, true, (99329/1000000)⟩, ⟨236, true, (98531/1000000)⟩, ⟨26, true, (30549/250000)⟩, ⟨467, true, (142729/1000000)⟩, ⟨167, true, (5577/25000)⟩, ⟨567, true, (53451/500000)⟩, ⟨156, true, (221871/500000)⟩, ⟨146, true, (61921/200000)⟩, ⟨67, true, (2733/12500)⟩, ⟨56, true, (441291/1000000)⟩, ⟨46, true, (2163/10000)⟩, ⟨137, false, (290541/500000)⟩, ⟨347, true, (90661/500000)⟩, ⟨135, false, (874881/1000000)⟩, ⟨123, true, (1919/6250)⟩, ⟨138, true, (22981/62500)⟩, ⟨125, true, (98297/250000)⟩, ⟨45, true, (4582/15625)⟩, ⟨13, true, (123/1000)⟩, ⟨47, true, (6703/62500)⟩, ⟨246, true, (5867/50000)⟩, ⟨256, true, (203621/1000000)⟩, ⟨345, true, (125119/1000000)⟩, ⟨148, true, (217691/1000000)⟩, ⟨58, true, (24029/62500)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 29, 31, 34, 38, 41, 46, 48, 52, 55, 56, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 50, [10, 30, 8], ⟨235, true, (109363/250000)⟩⟩, ⟨.polynomial 51, [11, 5, 59], ⟨237, true, (168241/500000)⟩⟩, ⟨.polynomial 80, [12, 64, 59], ⟨238, true, (284531/1000000)⟩⟩, ⟨.polynomial 52, [12, 62, 19], ⟨134, true, (250967/500000)⟩⟩, ⟨.polynomial 53, [63, 62, 17], ⟨137, true, (10227/25000)⟩⟩, ⟨.polynomial 54, [75, 31, 7, 6, 53], ⟨24, true, (21439/100000)⟩⟩, ⟨.polynomial 81, [29, 64, 4, 65, 26], ⟨236, true, (102993/1000000)⟩⟩, ⟨.polynomial 55, [38, 31, 68, 67, 46], ⟨358, true, (6133/40000)⟩⟩]
def state19 : List Endpoint := [⟨358, true, (6133/40000)⟩, ⟨236, true, (102993/1000000)⟩, ⟨24, true, (21439/100000)⟩, ⟨137, true, (10227/25000)⟩, ⟨134, true, (250967/500000)⟩, ⟨238, true, (284531/1000000)⟩, ⟨237, true, (168241/500000)⟩, ⟨235, true, (109363/250000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 56, [4, 66, 29, 67, 28], ⟨346, true, (13669/125000)⟩⟩, ⟨.polynomial 9, [10, 63, 35, 70, 47], ⟨48, true, (42663/200000)⟩⟩, ⟨.polynomial 82, [74, 15, 39, 42, 16], ⟨248, true, (1971/12500)⟩⟩, ⟨.polynomial 10, [7, 65, 72, 67, 49], ⟨148, true, (118671/500000)⟩⟩, ⟨.polynomial 60, [72, 66, 4, 68, 52], ⟨345, true, (127863/1000000)⟩⟩, ⟨.polynomial 12, [40, 64, 78, 73, 54], ⟨15, true, (110117/1000000)⟩⟩, ⟨.polynomial 62, [37, 32, 73, 16, 7, 0, 62], ⟨126, true, (209237/1000000)⟩⟩, ⟨.polynomial 13, [38, 81, 10, 17, 13, 1, 63], ⟨127, true, (258329/1000000)⟩⟩]
def state20 : List Endpoint := [⟨127, true, (258329/1000000)⟩, ⟨126, true, (209237/1000000)⟩, ⟨15, true, (110117/1000000)⟩, ⟨345, true, (127863/1000000)⟩, ⟨148, true, (118671/500000)⟩, ⟨248, true, (1971/12500)⟩, ⟨48, true, (42663/200000)⟩, ⟨346, true, (13669/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 63, [39, 49, 40, 18, 13, 2, 64], ⟨128, true, (167671/500000)⟩⟩, ⟨.polynomial 83, [5, 85, 41, 43, 78, 3, 56], ⟨58, true, (24513/62500)⟩⟩, ⟨.polynomial 64, [72, 18, 10, 46, 79, 84, 56], ⟨78, true, (204981/1000000)⟩⟩, ⟨.polynomial 14, [87, 81, 11, 30, 1, 12, 66], ⟨256, true, (13429/62500)⟩⟩, ⟨.polynomial 65, [16, 82, 8, 13, 81, 5, 62], ⟨246, true, (1641/12500)⟩⟩, ⟨.polynomial 15, [8, 5, 77, 19, 17, 84, 43], ⟨247, true, (99207/500000)⟩⟩, ⟨.polynomial 67, [7, 14, 84, 82, 5, 30, 68], ⟨168, true, (7543/40000)⟩⟩, ⟨.polynomial 68, [25, 18, 86, 50, 89, 46, 45], ⟨27, true, (229529/1000000)⟩⟩]
def state21 : List Endpoint := [⟨27, true, (229529/1000000)⟩, ⟨168, true, (7543/40000)⟩, ⟨247, true, (99207/500000)⟩, ⟨246, true, (1641/12500)⟩, ⟨256, true, (13429/62500)⟩, ⟨78, true, (204981/1000000)⟩, ⟨58, true, (24513/62500)⟩, ⟨128, true, (167671/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 69, [3, 19, 36, 47, 2, 83, 63], ⟨267, true, (160859/1000000)⟩⟩, ⟨.polynomial 70, [30, 48, 87, 21, 14, 84, 67], ⟨246, true, (4397/31250)⟩⟩, ⟨.polynomial 71, [94, 79, 12, 47, 53, 81, 48], ⟨47, true, (109669/1000000)⟩⟩, ⟨.polynomial 72, [15, 35, 51, 34, 88, 42, 66], ⟨568, true, (170673/1000000)⟩⟩, ⟨.polynomial 73, [5, 83, 33, 80, 16, 42, 34], ⟨578, true, (113049/1000000)⟩⟩, ⟨.polynomial 84, [16, 6, 83, 88, 90, 44, 35], ⟨358, true, (77871/500000)⟩⟩, ⟨.polynomial 74, [84, 25, 0, 83, 91, 82, 68], ⟨178, true, (99963/500000)⟩⟩, ⟨.polynomial 23, [101, 3, 99, 93, 33, 88, 77], ⟨68, true, (155347/1000000)⟩⟩]
def state22 : List Endpoint := [⟨68, true, (155347/1000000)⟩, ⟨178, true, (99963/500000)⟩, ⟨358, true, (77871/500000)⟩, ⟨578, true, (113049/1000000)⟩, ⟨568, true, (170673/1000000)⟩, ⟨47, true, (109669/1000000)⟩, ⟨246, true, (4397/31250)⟩, ⟨267, true, (160859/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨68, true, (155347/1000000)⟩, ⟨178, true, (99963/500000)⟩, ⟨358, true, (77871/500000)⟩, ⟨578, true, (113049/1000000)⟩, ⟨568, true, (170673/1000000)⟩, ⟨47, true, (109669/1000000)⟩, ⟨246, true, (4397/31250)⟩, ⟨267, true, (160859/1000000)⟩, ⟨27, true, (229529/1000000)⟩, ⟨256, true, (13429/62500)⟩, ⟨78, true, (204981/1000000)⟩, ⟨127, true, (258329/1000000)⟩, ⟨15, true, (110117/1000000)⟩, ⟨345, true, (127863/1000000)⟩, ⟨148, true, (118671/500000)⟩, ⟨48, true, (42663/200000)⟩, ⟨346, true, (13669/125000)⟩, ⟨236, true, (102993/1000000)⟩, ⟨24, true, (21439/100000)⟩, ⟨137, true, (10227/25000)⟩, ⟨235, true, (109363/250000)⟩, ⟨37, true, (2529/6250)⟩, ⟨25, true, (393119/1000000)⟩, ⟨579, false, (2077/10000)⟩, ⟨468, true, (116409/1000000)⟩, ⟨356, true, (1353/10000)⟩, ⟨146, true, (61921/200000)⟩, ⟨67, true, (2733/12500)⟩, ⟨46, true, (2163/10000)⟩, ⟨123, true, (1919/6250)⟩, ⟨125, true, (98297/250000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 16, 18, 19, 20, 22, 23, 25, 26, 27, 31, 32, 34, 35, 37, 40, 48, 49, 51, 55, 57, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 25, [57, 59, 30, 54, 29, 4, 43], ⟨168, true, (20387/100000)⟩⟩, ⟨.polynomial 85, [14, 0, 54, 55, 58, 25, 37], ⟨568, true, (184191/1000000)⟩⟩, ⟨.polynomial 86, [36, 47, 22], ⟨25, false, (688043/1000000)⟩⟩, ⟨.polynomial 86, [37, 25, 48], ⟨235, false, (91547/125000)⟩⟩, ⟨.polynomial 75, [38, 70, 33], ⟨13, true, (472/3125)⟩⟩, ⟨.polynomial 26, [13, 68, 65], ⟨25, true, (415529/1000000)⟩⟩, ⟨.polynomial 27, [70, 34, 22], ⟨34, true, (104663/250000)⟩⟩, ⟨.polynomial 87, [71, 7, 61], ⟨38, true, (341347/1000000)⟩⟩]
def state23 : List Endpoint := [⟨38, true, (341347/1000000)⟩, ⟨34, true, (104663/250000)⟩, ⟨25, true, (415529/1000000)⟩, ⟨13, true, (472/3125)⟩, ⟨235, false, (91547/125000)⟩, ⟨25, false, (688043/1000000)⟩, ⟨568, true, (184191/1000000)⟩, ⟨168, true, (20387/100000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 29, [13, 71, 60], ⟨45, true, (295669/1000000)⟩⟩, ⟨.polynomial 88, [72, 19, 12], ⟨58, true, (41103/100000)⟩⟩, ⟨.polynomial 76, [27, 16, 26], ⟨234, true, (353049/1000000)⟩⟩, ⟨.polynomial 30, [28, 20, 36], ⟨235, true, (453157/1000000)⟩⟩, ⟨.polynomial 77, [29, 19, 67], ⟨237, true, (89213/250000)⟩⟩, ⟨.polynomial 89, [30, 72, 67], ⟨238, true, (288993/1000000)⟩⟩, ⟨.polynomial 31, [74, 25, 63], ⟨125, true, (444329/1000000)⟩⟩, ⟨.polynomial 78, [31, 71, 41], ⟨134, true, (511957/1000000)⟩⟩]
def state24 : List Endpoint := [⟨134, true, (511957/1000000)⟩, ⟨125, true, (444329/1000000)⟩, ⟨238, true, (288993/1000000)⟩, ⟨237, true, (89213/250000)⟩, ⟨235, true, (453157/1000000)⟩, ⟨234, true, (353049/1000000)⟩, ⟨58, true, (41103/100000)⟩, ⟨45, true, (295669/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 33, [72, 70, 15], ⟨138, true, (38987/100000)⟩⟩, ⟨.polynomial 79, [66, 20, 18], ⟨158, true, (16239/40000)⟩⟩, ⟨.polynomial 37, [7], ⟨123, true, (353049/1000000)⟩⟩, ⟨.polynomial 39, [3], ⟨145, false, (488043/1000000)⟩⟩, ⟨.polynomial 40, [33], ⟨135, false, (872137/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [18, 81, 84, 29, 88, 66], ⟨37, false, (31349/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [19, 82, 85, 30, 56, 18], ⟨237, false, (35503/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [20, 83, 86, 31, 16, 12, 36], ⟨347, true, (39521/200000)⟩⟩]
def state25 : List Endpoint := [⟨347, true, (39521/200000)⟩, ⟨237, false, (35503/62500)⟩, ⟨37, false, (31349/50000)⟩, ⟨135, false, (872137/1000000)⟩, ⟨145, false, (488043/1000000)⟩, ⟨123, true, (353049/1000000)⟩, ⟨158, true, (16239/40000)⟩, ⟨138, true, (38987/100000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [21, 84, 87, 32, 89, 12], ⟨357, true, (9691/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [22, 85, 88, 33, 20, 6, 4], ⟨137, false, (113647/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [23, 86, 89, 34, 18, 12, 28], ⟨378, true, (4971/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [72, 2, 90, 48, 39, 84], ⟨157, true, (23279/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [6, 83, 55, 92, 19, 41, 80], ⟨456, true, (135219/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [25, 54, 38, 46, 95, 24, 41], ⟨16, true, (56217/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [72, 84, 89, 47, 48, 23, 45], ⟨46, true, (128803/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [73, 85, 90, 48, 25, 96, 21], ⟨56, true, (236357/500000)⟩⟩]
def state26 : List Endpoint := [⟨56, true, (236357/500000)⟩, ⟨46, true, (128803/500000)⟩, ⟨16, true, (56217/500000)⟩, ⟨456, true, (135219/1000000)⟩, ⟨157, true, (23279/250000)⟩, ⟨378, true, (4971/25000)⟩, ⟨137, false, (113647/200000)⟩, ⟨357, true, (9691/62500)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [74, 86, 91, 49, 40, 53, 42], ⟨67, true, (253091/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [75, 87, 92, 50, 94, 17, 47], ⟨146, true, (336411/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,1, false⟩, [76, 88, 93, 51, 19, 91, 16], ⟨156, true, (476009/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [77, 89, 94, 52, 95, 10, 38], ⟨567, true, (2777/25000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [78, 90, 95, 53, 47, 55, 37], ⟨167, true, (128669/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [78, 9, 48, 97, 43, 8, 3], ⟨467, true, (79089/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [17, 3, 94, 63, 103, 33], ⟨36, true, (24359/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [18, 4, 95, 64, 20, 24], ⟨126, true, (240073/1000000)⟩⟩]
def state27 : List Endpoint := [⟨126, true, (240073/1000000)⟩, ⟨36, true, (24359/250000)⟩, ⟨467, true, (79089/500000)⟩, ⟨167, true, (128669/500000)⟩, ⟨567, true, (2777/25000)⟩, ⟨156, true, (476009/1000000)⟩, ⟨146, true, (336411/1000000)⟩, ⟨67, true, (253091/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨126, true, (240073/1000000)⟩, ⟨36, true, (24359/250000)⟩, ⟨467, true, (79089/500000)⟩, ⟨167, true, (128669/500000)⟩, ⟨567, true, (2777/25000)⟩, ⟨156, true, (476009/1000000)⟩, ⟨146, true, (336411/1000000)⟩, ⟨67, true, (253091/1000000)⟩, ⟨56, true, (236357/500000)⟩, ⟨46, true, (128803/500000)⟩, ⟨16, true, (56217/500000)⟩, ⟨157, true, (23279/250000)⟩, ⟨378, true, (4971/25000)⟩, ⟨137, false, (113647/200000)⟩, ⟨357, true, (9691/62500)⟩, ⟨347, true, (39521/200000)⟩, ⟨237, false, (35503/62500)⟩, ⟨135, false, (872137/1000000)⟩, ⟨145, false, (488043/1000000)⟩, ⟨123, true, (353049/1000000)⟩, ⟨138, true, (38987/100000)⟩, ⟨134, true, (511957/1000000)⟩, ⟨125, true, (444329/1000000)⟩, ⟨237, true, (89213/250000)⟩, ⟨58, true, (41103/100000)⟩, ⟨45, true, (295669/1000000)⟩, ⟨25, true, (415529/1000000)⟩, ⟨13, true, (472/3125)⟩, ⟨235, false, (91547/125000)⟩, ⟨25, false, (688043/1000000)⟩, ⟨568, true, (184191/1000000)⟩, ⟨168, true, (20387/100000)⟩, ⟨68, true, (155347/1000000)⟩, ⟨246, true, (4397/31250)⟩, ⟨256, true, (13429/62500)⟩, ⟨127, true, (258329/1000000)⟩, ⟨15, true, (110117/1000000)⟩, ⟨345, true, (127863/1000000)⟩, ⟨148, true, (118671/500000)⟩, ⟨137, true, (10227/25000)⟩, ⟨579, false, (2077/10000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 27, 30, 31, 34, 35, 36, 37, 38, 39, 40, 46, 49, 51, 52, 53, 54, 59, 63, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 84, 85, 86, 87, 88, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 106, 107] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [17, 11, 39, 14, 71, 26, 70], ⟨27, true, (244283/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [18, 12, 40, 15, 65, 59, 39], ⟨478, true, (59331/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [15, 5, 63, 64, 21, 25], ⟨236, true, (23237/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,5, false⟩, [16, 6, 64, 65, 31, 25, 69], ⟨256, false, (404707/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [17, 7, 65, 66, 25, 19], ⟨346, true, (11613/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [18, 8, 66, 67, 68, 19], ⟨356, true, (1737/12500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,8, false⟩, [19, 9, 67, 68, 26, 18], ⟨368, true, (96351/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [20, 10, 68, 69, 44, 67, 66], ⟨456, true, (13923/100000)⟩⟩]
def state28 : List Endpoint := [⟨456, true, (13923/100000)⟩, ⟨368, true, (96351/1000000)⟩, ⟨356, true, (1737/12500)⟩, ⟨346, true, (11613/100000)⟩, ⟨256, false, (404707/1000000)⟩, ⟨236, true, (23237/200000)⟩, ⟨478, true, (59331/500000)⟩, ⟨27, true, (244283/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [21, 11, 69, 70, 54, 65], ⟨146, false, (18791/40000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [22, 12, 70, 71, 73, 47, 7], ⟨468, true, (120823/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,9, true⟩, [23, 13, 71, 72, 60, 51, 50], ⟨569, false, (581259/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 1,7, false⟩, [24, 14, 72, 73, 24], ⟨167, false, (76447/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [30, 23, 69, 71, 45, 46, 12], ⟨267, true, (173771/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,9, true⟩, [31, 24, 70, 72, 55, 54], ⟨579, false, (12597/62500)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [3, 68, 69, 18, 50, 24, 82], ⟨17, true, (3089/31250)⟩⟩, ⟨.polynomial 46, [14, 84, 81], ⟨25, true, (430283/1000000)⟩⟩]
def state29 : List Endpoint := [⟨25, true, (430283/1000000)⟩, ⟨17, true, (3089/31250)⟩, ⟨579, false, (12597/62500)⟩, ⟨267, true, (173771/1000000)⟩, ⟨167, false, (76447/200000)⟩, ⟨569, false, (581259/1000000)⟩, ⟨468, true, (120823/1000000)⟩, ⟨146, false, (18791/40000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 47, [17, 25, 11], ⟨34, true, (117793/250000)⟩⟩, ⟨.polynomial 90, [18, 25, 11], ⟨35, true, (70911/100000)⟩⟩, ⟨.polynomial 48, [19, 25, 79], ⟨37, true, (443527/1000000)⟩⟩, ⟨.polynomial 91, [20, 51, 12], ⟨38, true, (174567/500000)⟩⟩, ⟨.polynomial 49, [17, 53, 15], ⟨234, true, (373019/1000000)⟩⟩, ⟨.polynomial 50, [18, 55, 15], ⟨235, true, (470009/1000000)⟩⟩, ⟨.polynomial 51, [19, 9, 83], ⟨237, true, (95739/250000)⟩⟩, ⟨.polynomial 80, [20, 88, 16], ⟨238, true, (4774/15625)⟩⟩]
def state30 : List Endpoint := [⟨238, true, (4774/15625)⟩, ⟨237, true, (95739/250000)⟩, ⟨235, true, (470009/1000000)⟩, ⟨234, true, (373019/1000000)⟩, ⟨38, true, (174567/500000)⟩, ⟨37, true, (443527/1000000)⟩, ⟨35, true, (70911/100000)⟩, ⟨34, true, (117793/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 92, [90, 59, 35], ⟨125, true, (88889/200000)⟩⟩, ⟨.polynomial 52, [20, 87, 31], ⟨134, true, (545541/1000000)⟩⟩, ⟨.polynomial 93, [20, 88, 31], ⟨135, true, (707969/1000000)⟩⟩, ⟨.polynomial 53, [89, 88, 30], ⟨137, true, (221669/500000)⟩⟩, ⟨.polynomial 94, [90, 21, 59], ⟨138, true, (393221/1000000)⟩⟩, ⟨.polynomial 95, [88, 86, 40], ⟨145, true, (69779/250000)⟩⟩, ⟨.polynomial 54, [101, 55, 14, 13, 83], ⟨24, true, (65669/250000)⟩⟩, ⟨.polynomial 96, [13, 93, 58, 25, 48], ⟨36, true, (99681/1000000)⟩⟩]
def state31 : List Endpoint := [⟨36, true, (99681/1000000)⟩, ⟨24, true, (65669/250000)⟩, ⟨145, true, (69779/250000)⟩, ⟨138, true, (393221/1000000)⟩, ⟨137, true, (221669/500000)⟩, ⟨135, true, (707969/1000000)⟩, ⟨134, true, (545541/1000000)⟩, ⟨125, true, (88889/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 81, [51, 93, 9, 94, 45], ⟨236, true, (60229/500000)⟩⟩, ⟨.polynomial 55, [70, 4, 97, 6, 79], ⟨358, true, (161053/1000000)⟩⟩, ⟨.polynomial 56, [8, 95, 49, 96, 47], ⟨346, true, (60813/500000)⟩⟩, ⟨.polynomial 97, [97, 47, 6, 96, 48], ⟨368, true, (96899/1000000)⟩⟩, ⟨.polynomial 9, [19, 94, 61, 100, 81], ⟨48, true, (233059/1000000)⟩⟩, ⟨.polynomial 82, [104, 27, 70, 75, 28], ⟨248, true, (45061/250000)⟩⟩, ⟨.polynomial 10, [12, 96, 102, 8, 83], ⟨148, true, (250631/1000000)⟩⟩, ⟨.polynomial 98, [23, 76, 64, 17, 92], ⟨245, true, (110659/500000)⟩⟩]
def state32 : List Endpoint := [⟨245, true, (110659/500000)⟩, ⟨148, true, (250631/1000000)⟩, ⟨248, true, (45061/250000)⟩, ⟨48, true, (233059/1000000)⟩, ⟨368, true, (96899/1000000)⟩, ⟨346, true, (60813/500000)⟩, ⟨358, true, (161053/1000000)⟩, ⟨236, true, (60229/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨245, true, (110659/500000)⟩, ⟨148, true, (250631/1000000)⟩, ⟨248, true, (45061/250000)⟩, ⟨48, true, (233059/1000000)⟩, ⟨368, true, (96899/1000000)⟩, ⟨346, true, (60813/500000)⟩, ⟨358, true, (161053/1000000)⟩, ⟨236, true, (60229/500000)⟩, ⟨36, true, (99681/1000000)⟩, ⟨24, true, (65669/250000)⟩, ⟨145, true, (69779/250000)⟩, ⟨138, true, (393221/1000000)⟩, ⟨137, true, (221669/500000)⟩, ⟨135, true, (707969/1000000)⟩, ⟨134, true, (545541/1000000)⟩, ⟨125, true, (88889/200000)⟩, ⟨238, true, (4774/15625)⟩, ⟨237, true, (95739/250000)⟩, ⟨235, true, (470009/1000000)⟩, ⟨234, true, (373019/1000000)⟩, ⟨38, true, (174567/500000)⟩, ⟨37, true, (443527/1000000)⟩, ⟨35, true, (70911/100000)⟩, ⟨25, true, (430283/1000000)⟩, ⟨17, true, (3089/31250)⟩, ⟨579, false, (12597/62500)⟩, ⟨167, false, (76447/200000)⟩, ⟨468, true, (120823/1000000)⟩, ⟨146, false, (18791/40000)⟩, ⟨456, true, (13923/100000)⟩, ⟨256, false, (404707/1000000)⟩, ⟨467, true, (79089/500000)⟩, ⟨567, true, (2777/25000)⟩, ⟨156, true, (476009/1000000)⟩, ⟨146, true, (336411/1000000)⟩, ⟨67, true, (253091/1000000)⟩, ⟨56, true, (236357/500000)⟩, ⟨46, true, (128803/500000)⟩, ⟨378, true, (4971/25000)⟩, ⟨137, false, (113647/200000)⟩, ⟨347, true, (39521/200000)⟩, ⟨237, false, (35503/62500)⟩, ⟨135, false, (872137/1000000)⟩, ⟨123, true, (353049/1000000)⟩, ⟨58, true, (41103/100000)⟩, ⟨45, true, (295669/1000000)⟩, ⟨13, true, (472/3125)⟩, ⟨235, false, (91547/125000)⟩, ⟨25, false, (688043/1000000)⟩, ⟨568, true, (184191/1000000)⟩, ⟨15, true, (110117/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 30, 31, 32, 36, 42, 44, 45, 46, 47, 48, 49, 52, 53, 55, 56, 57, 59, 64, 65, 67, 68, 69, 70, 76, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 104, 105, 106, 108, 109, 110, 111] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 11, [22, 73, 75, 18, 48], ⟨357, true, (9961/62500)⟩⟩, ⟨.polynomial 99, [51, 0, 76, 14, 63], ⟨157, true, (95141/1000000)⟩⟩, ⟨.polynomial 60, [15, 69, 8, 12, 58], ⟨345, true, (66001/500000)⟩⟩, ⟨.polynomial 100, [49, 69, 27, 17, 42], ⟨14, true, (5981/50000)⟩⟩, ⟨.polynomial 12, [50, 69, 78, 17, 61], ⟨15, true, (115779/1000000)⟩⟩, ⟨.polynomial 101, [48, 38, 20, 75, 47], ⟨126, true, (120043/500000)⟩⟩, ⟨.polynomial 102, [0, 55, 78, 39, 36], ⟨168, true, (218653/1000000)⟩⟩, ⟨.polynomial 103, [77, 39, 76, 40, 33], ⟨356, true, (71421/500000)⟩⟩]
def state33 : List Endpoint := [⟨356, true, (71421/500000)⟩, ⟨168, true, (218653/1000000)⟩, ⟨126, true, (120043/500000)⟩, ⟨15, true, (115779/1000000)⟩, ⟨14, true, (5981/50000)⟩, ⟨345, true, (66001/500000)⟩, ⟨157, true, (95141/1000000)⟩, ⟨357, true, (9961/62500)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 104, [37, 1, 35, 41, 36], ⟨568, true, (187229/1000000)⟩⟩, ⟨.polynomial 105, [28, 4, 23, 32, 52, 54, 71], ⟨124, true, (436181/1000000)⟩⟩, ⟨.polynomial 62, [53, 46, 80, 33, 17, 5, 72], ⟨126, true, (125987/500000)⟩⟩, ⟨.polynomial 13, [54, 86, 23, 34, 28, 6, 73], ⟨127, true, (152843/500000)⟩⟩, ⟨.polynomial 63, [55, 56, 23, 35, 28, 7, 74], ⟨128, true, (199479/500000)⟩⟩, ⟨.polynomial 65, [27, 85, 14, 20, 84, 2, 71], ⟨246, true, (30249/200000)⟩⟩, ⟨.polynomial 15, [11, 2, 24, 31, 28, 87, 56], ⟨247, true, (227/1000)⟩⟩, ⟨.polynomial 106, [12, 2, 25, 31, 28, 17, 70], ⟨258, true, (92077/250000)⟩⟩]
def state34 : List Endpoint := [⟨258, true, (92077/250000)⟩, ⟨247, true, (227/1000)⟩, ⟨246, true, (30249/200000)⟩, ⟨128, true, (199479/500000)⟩, ⟨127, true, (152843/500000)⟩, ⟨126, true, (125987/500000)⟩, ⟨124, true, (436181/1000000)⟩, ⟨568, true, (187229/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 68, [39, 28, 89, 62, 91, 59, 58], ⟨27, true, (272481/1000000)⟩⟩, ⟨.polynomial 107, [17, 87, 46, 60, 3, 30, 72], ⟨256, true, (122617/500000)⟩⟩, ⟨.polynomial 69, [4, 30, 49, 61, 3, 88, 73], ⟨267, true, (99867/500000)⟩⟩, ⟨.polynomial 70, [46, 62, 91, 33, 21, 89, 77], ⟨246, true, (39911/250000)⟩⟩, ⟨.polynomial 108, [11, 63, 92, 33, 4, 90, 50], ⟨138, true, (205327/500000)⟩⟩, ⟨.polynomial 109, [10, 59, 93, 33, 8, 90, 62], ⟨168, true, (2261/10000)⟩⟩, ⟨.polynomial 110, [43, 23, 60, 18, 42, 88, 77], ⟨78, true, (1161/5000)⟩⟩, ⟨.polynomial 111, [41, 24, 29, 13, 39, 33, 78], ⟨258, true, (189547/500000)⟩⟩]
def state35 : List Endpoint := [⟨258, true, (189547/500000)⟩, ⟨78, true, (1161/5000)⟩, ⟨168, true, (2261/10000)⟩, ⟨138, true, (205327/500000)⟩, ⟨246, true, (39911/250000)⟩, ⟨267, true, (99867/500000)⟩, ⟨256, true, (122617/500000)⟩, ⟨27, true, (272481/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 71, [46, 90, 19, 64, 70, 92, 66], ⟨47, true, (58977/500000)⟩⟩, ⟨.polynomial 72, [26, 17, 4, 54, 96, 58, 80], ⟨568, true, (190353/1000000)⟩⟩, ⟨.polynomial 73, [4, 94, 53, 24, 27, 58, 54], ⟨578, true, (32123/250000)⟩⟩, ⟨.polynomial 84, [24, 5, 94, 97, 98, 60, 55], ⟨358, true, (11011/62500)⟩⟩, ⟨.polynomial 74, [95, 40, 0, 94, 99, 26, 82], ⟨178, true, (217199/1000000)⟩⟩, ⟨.polynomial 23, [106, 3, 51, 101, 52, 33, 76], ⟨68, true, (171147/1000000)⟩⟩, ⟨.polynomial 25, [43, 102, 45, 34, 73, 4, 77], ⟨168, true, (48093/200000)⟩⟩, ⟨.polynomial 86, [84, 93, 49], ⟨25, false, (327743/500000)⟩⟩]
def state36 : List Endpoint := [⟨25, false, (327743/500000)⟩, ⟨168, true, (48093/200000)⟩, ⟨68, true, (171147/1000000)⟩, ⟨178, true, (217199/1000000)⟩, ⟨358, true, (11011/62500)⟩, ⟨578, true, (32123/250000)⟩, ⟨568, true, (190353/1000000)⟩, ⟨47, true, (58977/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨25, false, (327743/500000)⟩, ⟨168, true, (48093/200000)⟩, ⟨68, true, (171147/1000000)⟩, ⟨178, true, (217199/1000000)⟩, ⟨358, true, (11011/62500)⟩, ⟨578, true, (32123/250000)⟩, ⟨47, true, (58977/500000)⟩, ⟨258, true, (189547/500000)⟩, ⟨78, true, (1161/5000)⟩, ⟨138, true, (205327/500000)⟩, ⟨246, true, (39911/250000)⟩, ⟨267, true, (99867/500000)⟩, ⟨256, true, (122617/500000)⟩, ⟨27, true, (272481/1000000)⟩, ⟨247, true, (227/1000)⟩, ⟨127, true, (152843/500000)⟩, ⟨124, true, (436181/1000000)⟩, ⟨356, true, (71421/500000)⟩, ⟨15, true, (115779/1000000)⟩, ⟨345, true, (66001/500000)⟩, ⟨157, true, (95141/1000000)⟩, ⟨245, true, (110659/500000)⟩, ⟨148, true, (250631/1000000)⟩, ⟨248, true, (45061/250000)⟩, ⟨48, true, (233059/1000000)⟩, ⟨368, true, (96899/1000000)⟩, ⟨346, true, (60813/500000)⟩, ⟨236, true, (60229/500000)⟩, ⟨36, true, (99681/1000000)⟩, ⟨24, true, (65669/250000)⟩, ⟨137, true, (221669/500000)⟩, ⟨25, true, (430283/1000000)⟩, ⟨579, false, (12597/62500)⟩, ⟨156, true, (476009/1000000)⟩, ⟨146, true, (336411/1000000)⟩, ⟨67, true, (253091/1000000)⟩, ⟨56, true, (236357/500000)⟩, ⟨46, true, (128803/500000)⟩, ⟨123, true, (353049/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 17, 20, 22, 24, 27, 29, 30, 32, 33, 34, 35, 36, 37, 39, 40, 41, 44, 55, 57, 65, 66, 67, 68, 69, 75, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 86, [41, 31, 49], ⟨235, false, (173803/250000)⟩⟩, ⟨.polynomial 75, [42, 64, 39], ⟨13, true, (197049/1000000)⟩⟩, ⟨.polynomial 26, [15, 64, 62], ⟨25, true, (458481/1000000)⟩⟩, ⟨.polynomial 27, [31, 40, 29], ⟨34, true, (478913/1000000)⟩⟩, ⟨.polynomial 112, [32, 40, 21], ⟨35, true, (715237/1000000)⟩⟩, ⟨.polynomial 28, [33, 40, 61], ⟨37, true, (111443/250000)⟩⟩, ⟨.polynomial 87, [34, 8, 31], ⟨38, true, (367727/1000000)⟩⟩, ⟨.polynomial 29, [13, 69, 62], ⟨45, true, (151977/500000)⟩⟩]
def state37 : List Endpoint := [⟨45, true, (151977/500000)⟩, ⟨38, true, (367727/1000000)⟩, ⟨37, true, (111443/250000)⟩, ⟨35, true, (715237/1000000)⟩, ⟨34, true, (478913/1000000)⟩, ⟨25, true, (458481/1000000)⟩, ⟨13, true, (197049/1000000)⟩, ⟨235, false, (173803/250000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 88, [70, 16, 13], ⟨58, true, (113423/250000)⟩⟩, ⟨.polynomial 76, [36, 19, 35], ⟨234, true, (6277/15625)⟩⟩, ⟨.polynomial 30, [37, 22, 27], ⟨235, true, (254267/500000)⟩⟩, ⟨.polynomial 77, [38, 22, 67], ⟨237, true, (51649/125000)⟩⟩, ⟨.polynomial 89, [39, 71, 37], ⟨238, true, (310357/1000000)⟩⟩, ⟨.polynomial 31, [73, 28, 33], ⟨125, true, (493827/1000000)⟩⟩, ⟨.polynomial 78, [40, 71, 48], ⟨134, true, (551037/1000000)⟩⟩, ⟨.polynomial 113, [57, 55, 24], ⟨148, false, (279673/500000)⟩⟩]
def state38 : List Endpoint := [⟨148, false, (279673/500000)⟩, ⟨134, true, (551037/1000000)⟩, ⟨125, true, (493827/1000000)⟩, ⟨238, true, (310357/1000000)⟩, ⟨237, true, (51649/125000)⟩, ⟨235, true, (254267/500000)⟩, ⟨234, true, (6277/15625)⟩, ⟨58, true, (113423/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 114, [33, 73, 49], ⟨135, true, (711851/1000000)⟩⟩, ⟨.polynomial 33, [74, 42, 18], ⟨138, true, (107591/250000)⟩⟩, ⟨.polynomial 115, [73, 71, 38], ⟨145, true, (281141/1000000)⟩⟩, ⟨.polynomial 79, [39, 24, 22], ⟨158, true, (6888/15625)⟩⟩, ⟨.polynomial 37, [10], ⟨123, true, (6277/15625)⟩⟩, ⟨.polynomial 39, [2], ⟨134, false, (718859/1000000)⟩⟩, ⟨.polynomial 39, [7], ⟨145, false, (448963/1000000)⟩⟩, ⟨.polynomial 40, [42], ⟨135, false, (433999/500000)⟩⟩]
def state39 : List Endpoint := [⟨135, false, (433999/500000)⟩, ⟨145, false, (448963/1000000)⟩, ⟨134, false, (718859/1000000)⟩, ⟨123, true, (6277/15625)⟩, ⟨158, true, (6888/15625)⟩, ⟨145, true, (281141/1000000)⟩, ⟨138, true, (107591/250000)⟩, ⟨135, true, (711851/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 40, [7], ⟨345, false, (288149/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [25, 85, 87, 38, 21, 15, 44], ⟨347, true, (21949/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [26, 86, 88, 39, 21, 15], ⟨357, true, (173627/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [27, 87, 89, 40, 25, 6, 3], ⟨137, false, (268371/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [28, 88, 90, 41, 21, 15, 32], ⟨378, true, (22239/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [29, 89, 91, 42, 53, 52, 83], ⟨478, true, (125249/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, true⟩, [79, 3, 92, 24, 71, 29], ⟨237, false, (8329/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [80, 4, 93, 25, 49, 14], ⟨157, true, (19693/200000)⟩⟩]
def state40 : List Endpoint := [⟨157, true, (19693/200000)⟩, ⟨237, false, (8329/15625)⟩, ⟨478, true, (125249/1000000)⟩, ⟨378, true, (22239/100000)⟩, ⟨137, false, (268371/500000)⟩, ⟨357, true, (173627/1000000)⟩, ⟨347, true, (21949/100000)⟩, ⟨345, false, (288149/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [31, 49, 44, 59, 95, 30, 50], ⟨16, true, (133649/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,8, false⟩, [2, 89, 44, 60, 20, 4], ⟨368, true, (104401/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [81, 0, 93, 61, 63, 30, 58], ⟨46, true, (73237/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [82, 1, 94, 62, 32, 30, 26], ⟨56, true, (510967/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [83, 2, 95, 63, 49, 30, 44], ⟨67, true, (287731/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [84, 3, 96, 64, 53, 22, 59], ⟨146, true, (89947/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [85, 4, 97, 65, 52, 12, 8], ⟨467, true, (169981/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,1, false⟩, [86, 5, 98, 66, 25, 22, 19], ⟨156, true, (63969/125000)⟩⟩]
def state41 : List Endpoint := [⟨156, true, (63969/125000)⟩, ⟨467, true, (169981/1000000)⟩, ⟨146, true, (89947/250000)⟩, ⟨67, true, (287731/1000000)⟩, ⟨56, true, (510967/1000000)⟩, ⟨46, true, (73237/250000)⟩, ⟨368, true, (104401/1000000)⟩, ⟨16, true, (133649/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨156, true, (63969/125000)⟩, ⟨467, true, (169981/1000000)⟩, ⟨146, true, (89947/250000)⟩, ⟨67, true, (287731/1000000)⟩, ⟨56, true, (510967/1000000)⟩, ⟨46, true, (73237/250000)⟩, ⟨368, true, (104401/1000000)⟩, ⟨16, true, (133649/1000000)⟩, ⟨157, true, (19693/200000)⟩, ⟨237, false, (8329/15625)⟩, ⟨478, true, (125249/1000000)⟩, ⟨378, true, (22239/100000)⟩, ⟨137, false, (268371/500000)⟩, ⟨357, true, (173627/1000000)⟩, ⟨347, true, (21949/100000)⟩, ⟨345, false, (288149/1000000)⟩, ⟨135, false, (433999/500000)⟩, ⟨145, false, (448963/1000000)⟩, ⟨134, false, (718859/1000000)⟩, ⟨123, true, (6277/15625)⟩, ⟨145, true, (281141/1000000)⟩, ⟨138, true, (107591/250000)⟩, ⟨135, true, (711851/1000000)⟩, ⟨148, false, (279673/500000)⟩, ⟨134, true, (551037/1000000)⟩, ⟨125, true, (493827/1000000)⟩, ⟨237, true, (51649/125000)⟩, ⟨58, true, (113423/250000)⟩, ⟨45, true, (151977/500000)⟩, ⟨37, true, (111443/250000)⟩, ⟨25, true, (458481/1000000)⟩, ⟨13, true, (197049/1000000)⟩, ⟨235, false, (173803/250000)⟩, ⟨25, false, (327743/500000)⟩, ⟨178, true, (217199/1000000)⟩, ⟨358, true, (11011/62500)⟩, ⟨578, true, (32123/250000)⟩, ⟨258, true, (189547/500000)⟩, ⟨246, true, (39911/250000)⟩, ⟨256, true, (122617/500000)⟩, ⟨127, true, (152843/500000)⟩, ⟨356, true, (71421/500000)⟩, ⟨15, true, (115779/1000000)⟩, ⟨345, true, (66001/500000)⟩, ⟨245, true, (110659/500000)⟩, ⟨148, true, (250631/1000000)⟩, ⟨236, true, (60229/500000)⟩, ⟨137, true, (221669/500000)⟩, ⟨579, false, (12597/62500)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 28, 31, 32, 34, 37, 38, 39, 40, 43, 44, 45, 47, 50, 52, 55, 57, 58, 59, 61, 62, 67, 70, 72, 79, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [55, 6, 67, 46, 68, 13, 36], ⟨567, true, (24033/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [56, 7, 68, 47, 41, 48, 35], ⟨167, true, (143519/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [18, 2, 67, 43, 74, 32, 73], ⟨26, true, (66079/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [19, 3, 68, 44, 22, 28], ⟨126, true, (289759/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [20, 12, 51, 17, 76, 34, 75], ⟨27, true, (34959/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [21, 13, 52, 18, 21], ⟨157, false, (251033/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [18, 4, 70, 71, 37, 35], ⟨36, true, (5569/50000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [19, 5, 71, 72, 26, 33], ⟨236, true, (141199/1000000)⟩⟩]
def state42 : List Endpoint := [⟨236, true, (141199/1000000)⟩, ⟨36, true, (5569/50000)⟩, ⟨157, false, (251033/1000000)⟩, ⟨27, true, (34959/125000)⟩, ⟨126, true, (289759/1000000)⟩, ⟨26, true, (66079/500000)⟩, ⟨167, true, (143519/500000)⟩, ⟨567, true, (24033/200000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 2,5, false⟩, [20, 6, 72, 73, 40, 33, 76], ⟨256, false, (352619/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [21, 7, 73, 74, 33, 23], ⟨346, true, (133507/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [22, 8, 74, 75, 32, 23], ⟨356, true, (9589/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,8, false⟩, [23, 9, 75, 76, 32, 22], ⟨368, true, (113101/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [24, 10, 76, 77, 55, 32, 75], ⟨456, true, (18307/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [25, 11, 77, 78, 31, 74], ⟨146, false, (113409/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [26, 12, 78, 79, 80, 59, 24], ⟨468, true, (1259/10000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [27, 13, 79, 80, 31, 9], ⟨156, false, (610703/1000000)⟩⟩]
def state43 : List Endpoint := [⟨156, false, (610703/1000000)⟩, ⟨468, true, (1259/10000)⟩, ⟨146, false, (113409/250000)⟩, ⟨456, true, (18307/125000)⟩, ⟨368, true, (113101/1000000)⟩, ⟨356, true, (9589/62500)⟩, ⟨346, true, (133507/1000000)⟩, ⟨256, false, (352619/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 5,9, true⟩, [28, 14, 80, 81, 70, 65, 64], ⟨569, false, (285059/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 1,7, false⟩, [29, 15, 81, 82, 29], ⟨167, false, (175371/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 1,8, false⟩, [30, 16, 82, 83, 71, 52], ⟨168, false, (206629/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [36, 27, 80, 82, 57, 58, 15], ⟨267, true, (102163/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [4, 18, 19, 28, 82, 65, 5], ⟨478, true, (3233/25000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [4, 79, 80, 20, 63, 28, 90], ⟨17, true, (51673/500000)⟩⟩, ⟨.polynomial 46, [17, 92, 90], ⟨25, true, (58209/125000)⟩⟩, ⟨.polynomial 47, [16, 28, 13], ⟨34, true, (107567/200000)⟩⟩]
def state44 : List Endpoint := [⟨34, true, (107567/200000)⟩, ⟨25, true, (58209/125000)⟩, ⟨17, true, (51673/500000)⟩, ⟨478, true, (3233/25000)⟩, ⟨267, true, (102163/500000)⟩, ⟨168, false, (206629/500000)⟩, ⟨167, false, (175371/500000)⟩, ⟨569, false, (285059/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨34, true, (107567/200000)⟩, ⟨25, true, (58209/125000)⟩, ⟨17, true, (51673/500000)⟩, ⟨478, true, (3233/25000)⟩, ⟨267, true, (102163/500000)⟩, ⟨168, false, (206629/500000)⟩, ⟨167, false, (175371/500000)⟩, ⟨468, true, (1259/10000)⟩, ⟨146, false, (113409/250000)⟩, ⟨456, true, (18307/125000)⟩, ⟨368, true, (113101/1000000)⟩, ⟨356, true, (9589/62500)⟩, ⟨346, true, (133507/1000000)⟩, ⟨256, false, (352619/1000000)⟩, ⟨236, true, (141199/1000000)⟩, ⟨36, true, (5569/50000)⟩, ⟨26, true, (66079/500000)⟩, ⟨167, true, (143519/500000)⟩, ⟨567, true, (24033/200000)⟩, ⟨156, true, (63969/125000)⟩, ⟨467, true, (169981/1000000)⟩, ⟨146, true, (89947/250000)⟩, ⟨67, true, (287731/1000000)⟩, ⟨56, true, (510967/1000000)⟩, ⟨157, true, (19693/200000)⟩, ⟨237, false, (8329/15625)⟩, ⟨137, false, (268371/500000)⟩, ⟨345, false, (288149/1000000)⟩, ⟨135, false, (433999/500000)⟩, ⟨134, false, (718859/1000000)⟩, ⟨123, true, (6277/15625)⟩, ⟨148, false, (279673/500000)⟩, ⟨58, true, (113423/250000)⟩, ⟨45, true, (151977/500000)⟩, ⟨13, true, (197049/1000000)⟩, ⟨235, false, (173803/250000)⟩, ⟨25, false, (327743/500000)⟩, ⟨358, true, (11011/62500)⟩, ⟨258, true, (189547/500000)⟩, ⟨246, true, (39911/250000)⟩, ⟨256, true, (122617/500000)⟩, ⟨127, true, (152843/500000)⟩, ⟨15, true, (115779/1000000)⟩, ⟨345, true, (66001/500000)⟩, ⟨245, true, (110659/500000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 32, 33, 36, 39, 40, 42, 43, 47, 51, 52, 55, 56, 57, 59, 61, 62, 63, 64, 66, 67, 68, 74, 75, 76, 77, 79, 80, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 90, [15, 23, 11], ⟨35, true, (775771/1000000)⟩⟩, ⟨.polynomial 48, [16, 23, 57], ⟨37, true, (492111/1000000)⟩⟩, ⟨.polynomial 49, [16, 41, 14], ⟨234, true, (8687/20000)⟩⟩, ⟨.polynomial 50, [17, 43, 14], ⟨235, true, (539857/1000000)⟩⟩, ⟨.polynomial 51, [18, 8, 60], ⟨237, true, (17541/40000)⟩⟩, ⟨.polynomial 80, [19, 64, 15], ⟨238, true, (3473/10000)⟩⟩, ⟨.polynomial 92, [66, 47, 30], ⟨125, true, (497151/1000000)⟩⟩, ⟨.polynomial 52, [19, 64, 28], ⟨134, true, (117259/200000)⟩⟩]
def state45 : List Endpoint := [⟨134, true, (117259/200000)⟩, ⟨125, true, (497151/1000000)⟩, ⟨238, true, (3473/10000)⟩, ⟨237, true, (17541/40000)⟩, ⟨235, true, (539857/1000000)⟩, ⟨234, true, (8687/20000)⟩, ⟨37, true, (492111/1000000)⟩, ⟨35, true, (775771/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 93, [19, 65, 27], ⟨135, true, (23693/31250)⟩⟩, ⟨.polynomial 53, [66, 65, 26], ⟨137, true, (236519/500000)⟩⟩, ⟨.polynomial 95, [65, 63, 34], ⟨145, true, (56893/200000)⟩⟩, ⟨.polynomial 116, [74, 49, 12, 5, 46], ⟨28, true, (283343/1000000)⟩⟩, ⟨.polynomial 117, [9, 5, 42, 56, 47], ⟨124, true, (87699/200000)⟩⟩, ⟨.polynomial 118, [43, 50, 7, 4, 48], ⟨138, true, (480557/1000000)⟩⟩, ⟨.polynomial 81, [44, 70, 9, 71, 40], ⟨236, true, (36397/250000)⟩⟩, ⟨.polynomial 55, [58, 1, 73, 6, 44], ⟨358, true, (186329/1000000)⟩⟩]
def state46 : List Endpoint := [⟨358, true, (186329/1000000)⟩, ⟨236, true, (36397/250000)⟩, ⟨138, true, (480557/1000000)⟩, ⟨124, true, (87699/200000)⟩, ⟨28, true, (283343/1000000)⟩, ⟨145, true, (56893/200000)⟩, ⟨137, true, (236519/500000)⟩, ⟨135, true, (23693/31250)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 9, [16, 70, 49, 74, 43], ⟨48, true, (271687/1000000)⟩⟩, ⟨.polynomial 57, [14, 6, 4, 60, 46], ⟨245, true, (252399/1000000)⟩⟩, ⟨.polynomial 58, [15, 72, 0, 76, 45], ⟨248, true, (13853/62500)⟩⟩, ⟨.polynomial 10, [11, 73, 77, 8, 50], ⟨345, true, (144777/1000000)⟩⟩, ⟨.polynomial 10, [12, 74, 78, 9, 47], ⟨148, true, (281037/1000000)⟩⟩, ⟨.polynomial 98, [22, 1, 54, 17, 72], ⟨245, true, (66033/250000)⟩⟩, ⟨.polynomial 11, [21, 82, 84, 18, 58], ⟨357, true, (9333/50000)⟩⟩, ⟨.polynomial 99, [65, 0, 85, 14, 74], ⟨157, true, (52551/500000)⟩⟩]
def state47 : List Endpoint := [⟨157, true, (52551/500000)⟩, ⟨357, true, (9333/50000)⟩, ⟨245, true, (66033/250000)⟩, ⟨148, true, (281037/1000000)⟩, ⟨345, true, (144777/1000000)⟩, ⟨248, true, (13853/62500)⟩, ⟨245, true, (252399/1000000)⟩, ⟨48, true, (271687/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 60, [15, 78, 8, 13, 70], ⟨345, true, (73579/500000)⟩⟩, ⟨.polynomial 12, [59, 77, 86, 16, 72], ⟨15, true, (128747/1000000)⟩⟩, ⟨.polynomial 101, [56, 45, 19, 83, 54], ⟨126, true, (72529/250000)⟩⟩, ⟨.polynomial 119, [18, 6, 13, 16, 56], ⟨158, true, (121643/250000)⟩⟩, ⟨.polynomial 120, [18, 7, 14, 81, 57], ⟨178, true, (3861/15625)⟩⟩, ⟨.polynomial 121, [68, 48, 2, 38, 37], ⟨256, true, (273759/1000000)⟩⟩, ⟨.polynomial 121, [43, 38, 3, 39, 49], ⟨246, false, (57387/250000)⟩⟩, ⟨.polynomial 122, [1, 38, 90, 40, 0], ⟨568, true, (52371/250000)⟩⟩]
def state48 : List Endpoint := [⟨568, true, (52371/250000)⟩, ⟨246, false, (57387/250000)⟩, ⟨256, true, (273759/1000000)⟩, ⟨178, true, (3861/15625)⟩, ⟨158, true, (121643/250000)⟩, ⟨126, true, (72529/250000)⟩, ⟨15, true, (128747/1000000)⟩, ⟨345, true, (73579/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨568, true, (52371/250000)⟩, ⟨246, false, (57387/250000)⟩, ⟨178, true, (3861/15625)⟩, ⟨158, true, (121643/250000)⟩, ⟨126, true, (72529/250000)⟩, ⟨15, true, (128747/1000000)⟩, ⟨345, true, (73579/500000)⟩, ⟨157, true, (52551/500000)⟩, ⟨245, true, (66033/250000)⟩, ⟨148, true, (281037/1000000)⟩, ⟨248, true, (13853/62500)⟩, ⟨48, true, (271687/1000000)⟩, ⟨358, true, (186329/1000000)⟩, ⟨236, true, (36397/250000)⟩, ⟨138, true, (480557/1000000)⟩, ⟨28, true, (283343/1000000)⟩, ⟨145, true, (56893/200000)⟩, ⟨137, true, (236519/500000)⟩, ⟨135, true, (23693/31250)⟩, ⟨134, true, (117259/200000)⟩, ⟨238, true, (3473/10000)⟩, ⟨237, true, (17541/40000)⟩, ⟨234, true, (8687/20000)⟩, ⟨37, true, (492111/1000000)⟩, ⟨35, true, (775771/1000000)⟩, ⟨25, true, (58209/125000)⟩, ⟨17, true, (51673/500000)⟩, ⟨478, true, (3233/25000)⟩, ⟨168, false, (206629/500000)⟩, ⟨167, false, (175371/500000)⟩, ⟨468, true, (1259/10000)⟩, ⟨146, false, (113409/250000)⟩, ⟨456, true, (18307/125000)⟩, ⟨256, false, (352619/1000000)⟩, ⟨26, true, (66079/500000)⟩, ⟨167, true, (143519/500000)⟩, ⟨567, true, (24033/200000)⟩, ⟨156, true, (63969/125000)⟩, ⟨467, true, (169981/1000000)⟩, ⟨146, true, (89947/250000)⟩, ⟨56, true, (510967/1000000)⟩, ⟨237, false, (8329/15625)⟩, ⟨135, false, (433999/500000)⟩, ⟨134, false, (718859/1000000)⟩, ⟨123, true, (6277/15625)⟩, ⟨58, true, (113423/250000)⟩, ⟨45, true, (151977/500000)⟩, ⟨235, false, (173803/250000)⟩, ⟨246, true, (39911/250000)⟩, ⟨23, false, (249/1000)⟩, ⟨138, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 16, 17, 18, 20, 21, 22, 23, 24, 26, 27, 29, 30, 31, 33, 34, 35, 37, 38, 39, 40, 41, 45, 48, 49, 50, 51, 52, 53, 55, 57, 60, 61, 62, 64, 65, 67, 71, 77, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 94] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 123, [48, 35, 4, 38, 31], ⟨267, true, (209723/1000000)⟩⟩, ⟨.polynomial 124, [5, 31, 61, 40, 29], ⟨246, true, (169351/1000000)⟩⟩, ⟨.polynomial 125, [1, 32, 62, 40, 3], ⟨678, true, (183893/1000000)⟩⟩, ⟨.polynomial 102, [7, 3, 63, 40, 36], ⟨168, true, (153661/500000)⟩⟩, ⟨.polynomial 103, [62, 40, 61, 41, 33], ⟨356, true, (83777/500000)⟩⟩, ⟨.polynomial 126, [63, 2, 62, 1, 34], ⟨368, true, (65123/500000)⟩⟩, ⟨.polynomial 127, [44, 2, 36, 41, 37], ⟨678, true, (194819/1000000)⟩⟩, ⟨.polynomial 128, [24, 43, 64, 14, 36], ⟨357, true, (189931/1000000)⟩⟩]
def state49 : List Endpoint := [⟨357, true, (189931/1000000)⟩, ⟨678, true, (194819/1000000)⟩, ⟨368, true, (65123/500000)⟩, ⟨356, true, (83777/500000)⟩, ⟨168, true, (153661/500000)⟩, ⟨678, true, (183893/1000000)⟩, ⟨246, true, (169351/1000000)⟩, ⟨267, true, (209723/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 129, [15, 1, 44, 10, 37], ⟨578, true, (143037/1000000)⟩⟩, ⟨.polynomial 105, [31, 14, 28, 34, 53, 55, 62], ⟨124, true, (257303/500000)⟩⟩, ⟨.polynomial 62, [54, 50, 68, 35, 23, 15, 63], ⟨126, true, (304989/1000000)⟩⟩, ⟨.polynomial 13, [55, 73, 28, 36, 32, 16, 64], ⟨127, true, (358359/1000000)⟩⟩, ⟨.polynomial 63, [56, 57, 26, 37, 32, 17, 65], ⟨128, true, (16071/31250)⟩⟩, ⟨.polynomial 130, [19, 47, 59, 26, 37, 11, 46], ⟨34, true, (22129/40000)⟩⟩, ⟨.polynomial 131, [0, 74, 73, 48, 25, 27, 66], ⟨246, true, (179461/1000000)⟩⟩, ⟨.polynomial 14, [67, 48, 39, 75, 27, 49, 28], ⟨58, false, (91173/125000)⟩⟩]
def state50 : List Endpoint := [⟨58, false, (91173/125000)⟩, ⟨246, true, (179461/1000000)⟩, ⟨34, true, (22129/40000)⟩, ⟨128, true, (16071/31250)⟩, ⟨127, true, (358359/1000000)⟩, ⟨126, true, (304989/1000000)⟩, ⟨124, true, (257303/500000)⟩, ⟨578, true, (143037/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 132, [59, 49, 22, 5, 32, 29, 34], ⟨246, false, (220513/1000000)⟩⟩, ⟨.polynomial 132, [23, 6, 33, 30, 35, 2, 50], ⟨134, true, (630593/1000000)⟩⟩, ⟨.polynomial 132, [24, 7, 34, 31, 36, 3, 61], ⟨256, true, (154661/500000)⟩⟩, ⟨.polynomial 133, [25, 18, 75, 32, 11, 4, 52], ⟨347, true, (222583/1000000)⟩⟩, ⟨.polynomial 134, [26, 80, 75, 33, 79, 1, 3], ⟨358, true, (126959/500000)⟩⟩, ⟨.polynomial 135, [75, 34, 38, 6, 1, 10, 64], ⟨267, true, (115681/500000)⟩⟩, ⟨.polynomial 65, [4, 82, 31, 35, 81, 11, 72], ⟨246, true, (92699/500000)⟩⟩, ⟨.polynomial 136, [3, 83, 50, 36, 82, 1, 6], ⟨378, true, (69207/250000)⟩⟩]
def state51 : List Endpoint := [⟨378, true, (69207/250000)⟩, ⟨246, true, (92699/500000)⟩, ⟨267, true, (115681/500000)⟩, ⟨358, true, (126959/500000)⟩, ⟨347, true, (222583/1000000)⟩, ⟨256, true, (154661/500000)⟩, ⟨134, true, (630593/1000000)⟩, ⟨246, false, (220513/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 137, [74, 57, 42, 84, 3, 13, 37], ⟨158, false, (327481/500000)⟩⟩, ⟨.polynomial 137, [43, 85, 28, 38, 4, 14, 58], ⟨138, true, (24819/40000)⟩⟩, ⟨.polynomial 138, [43, 86, 28, 39, 2, 15, 76], ⟨267, true, (238257/1000000)⟩⟩, ⟨.polynomial 15, [33, 15, 43, 48, 9, 88, 69], ⟨247, true, (136017/500000)⟩⟩, ⟨.polynomial 66, [37, 49, 2, 0, 87, 16, 71], ⟨278, true, (90521/200000)⟩⟩, ⟨.polynomial 139, [45, 0, 38, 90, 84, 17, 4], ⟨247, true, (143683/500000)⟩⟩, ⟨.polynomial 18, [88, 1, 87, 17, 47, 90, 81], ⟨167, true, (12359/40000)⟩⟩, ⟨.polynomial 18, [89, 2, 88, 18, 48, 91, 60], ⟨238, true, (95449/250000)⟩⟩]
def state52 : List Endpoint := [⟨238, true, (95449/250000)⟩, ⟨167, true, (12359/40000)⟩, ⟨247, true, (143683/500000)⟩, ⟨278, true, (90521/200000)⟩, ⟨247, true, (136017/500000)⟩, ⟨267, true, (238257/1000000)⟩, ⟨138, true, (24819/40000)⟩, ⟨158, false, (327481/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨238, true, (95449/250000)⟩, ⟨167, true, (12359/40000)⟩, ⟨247, true, (143683/500000)⟩, ⟨278, true, (90521/200000)⟩, ⟨267, true, (238257/1000000)⟩, ⟨138, true, (24819/40000)⟩, ⟨158, false, (327481/500000)⟩, ⟨378, true, (69207/250000)⟩, ⟨246, true, (92699/500000)⟩, ⟨358, true, (126959/500000)⟩, ⟨246, false, (220513/1000000)⟩, ⟨58, false, (91173/125000)⟩, ⟨127, true, (358359/1000000)⟩, ⟨126, true, (304989/1000000)⟩, ⟨124, true, (257303/500000)⟩, ⟨578, true, (143037/1000000)⟩, ⟨357, true, (189931/1000000)⟩, ⟨368, true, (65123/500000)⟩, ⟨356, true, (83777/500000)⟩, ⟨157, true, (52551/500000)⟩, ⟨245, true, (66033/250000)⟩, ⟨148, true, (281037/1000000)⟩, ⟨248, true, (13853/62500)⟩, ⟨48, true, (271687/1000000)⟩, ⟨236, true, (36397/250000)⟩, ⟨28, true, (283343/1000000)⟩, ⟨145, true, (56893/200000)⟩, ⟨137, true, (236519/500000)⟩, ⟨135, true, (23693/31250)⟩, ⟨234, true, (8687/20000)⟩, ⟨37, true, (492111/1000000)⟩, ⟨35, true, (775771/1000000)⟩, ⟨25, true, (58209/125000)⟩, ⟨17, true, (51673/500000)⟩, ⟨478, true, (3233/25000)⟩, ⟨167, false, (175371/500000)⟩, ⟨468, true, (1259/10000)⟩, ⟨146, false, (113409/250000)⟩, ⟨456, true, (18307/125000)⟩, ⟨256, false, (352619/1000000)⟩, ⟨26, true, (66079/500000)⟩, ⟨156, true, (63969/125000)⟩, ⟨56, true, (510967/1000000)⟩, ⟨237, false, (8329/15625)⟩, ⟨134, false, (718859/1000000)⟩, ⟨123, true, (6277/15625)⟩, ⟨45, true, (151977/500000)⟩, ⟨235, false, (173803/250000)⟩, ⟨23, false, (249/1000)⟩, ⟨138, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨35, false, (220/251)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 15, 16, 20, 21, 22, 23, 24, 26, 27, 39, 40, 41, 42, 43, 45, 47, 48, 49, 50, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 69, 72, 73, 75, 76, 78, 79, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 18, [35, 50, 56, 3, 27, 58, 55], ⟨128, false, (354457/500000)⟩⟩, ⟨.polynomial 140, [41, 10, 59, 32, 26, 19, 48], ⟨68, true, (110167/500000)⟩⟩, ⟨.polynomial 141, [6, 11, 5, 20, 60, 18, 49], ⟨678, true, (22151/100000)⟩⟩, ⟨.polynomial 107, [23, 59, 41, 48, 11, 31, 42], ⟨134, true, (79393/125000)⟩⟩, ⟨.polynomial 142, [24, 9, 57, 49, 26, 32, 48], ⟨258, true, (20549/40000)⟩⟩, ⟨.polynomial 70, [41, 50, 63, 1, 27, 61, 54], ⟨246, true, (188781/1000000)⟩⟩, ⟨.polynomial 143, [8, 11, 40, 51, 28, 33, 50], ⟨278, true, (466159/1000000)⟩⟩, ⟨.polynomial 108, [46, 56, 65, 35, 2, 63, 52], ⟨568, false, (311207/1000000)⟩⟩]
def state53 : List Endpoint := [⟨568, false, (311207/1000000)⟩, ⟨278, true, (466159/1000000)⟩, ⟨246, true, (188781/1000000)⟩, ⟨258, true, (20549/40000)⟩, ⟨134, true, (79393/125000)⟩, ⟨678, true, (22151/100000)⟩, ⟨68, true, (110167/500000)⟩, ⟨128, false, (354457/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 144, [5, 53, 1, 64, 66, 35, 57], ⟨267, true, (255553/1000000)⟩⟩, ⟨.polynomial 145, [55, 16, 62, 39, 32, 25, 20], ⟨347, true, (49771/200000)⟩⟩, ⟨.polynomial 146, [24, 65, 23, 0, 4, 37, 53], ⟨146, true, (399689/1000000)⟩⟩, ⟨.polynomial 146, [25, 66, 24, 1, 5, 38, 48], ⟨237, true, (93933/200000)⟩⟩, ⟨.polynomial 146, [49, 55, 26, 67, 6, 39, 25], ⟨347, false, (171571/500000)⟩⟩, ⟨.polynomial 147, [41, 47, 18, 67, 22, 65, 0], ⟨158, true, (130679/250000)⟩⟩, ⟨.polynomial 72, [58, 6, 35, 32, 71, 55, 19], ⟨456, false, (103979/500000)⟩⟩, ⟨.polynomial 148, [60, 30, 20, 74, 15, 34, 14], ⟨357, true, (109529/500000)⟩⟩]
def state54 : List Endpoint := [⟨357, true, (109529/500000)⟩, ⟨456, false, (103979/500000)⟩, ⟨158, true, (130679/250000)⟩, ⟨347, false, (171571/500000)⟩, ⟨237, true, (93933/200000)⟩, ⟨146, true, (399689/1000000)⟩, ⟨347, true, (49771/200000)⟩, ⟨267, true, (255553/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 149, [37, 0, 21, 70, 73, 35, 60], ⟨578, true, (179509/1000000)⟩⟩, ⟨.polynomial 150, [46, 0, 19, 26, 5, 70, 4], ⟨258, true, (283579/500000)⟩⟩, ⟨.polynomial 151, [42, 1, 73, 0, 9, 27, 61], ⟨568, true, (67427/250000)⟩⟩, ⟨.polynomial 152, [33, 0, 32, 72, 13, 5, 56], ⟨258, true, (146503/250000)⟩⟩, ⟨.polynomial 153, [9, 3, 21, 73, 72, 1, 26], ⟨467, true, (191713/1000000)⟩⟩, ⟨.polynomial 154, [32, 56, 2, 54, 19, 40, 63], ⟨178, false, (400799/1000000)⟩⟩, ⟨.polynomial 74, [75, 49, 31, 74, 79, 41, 0], ⟨345, true, (193067/1000000)⟩⟩, ⟨.polynomial 155, [44, 78, 28, 2, 80, 24, 67], ⟨678, true, (48361/200000)⟩⟩]
def state55 : List Endpoint := [⟨678, true, (48361/200000)⟩, ⟨345, true, (193067/1000000)⟩, ⟨178, false, (400799/1000000)⟩, ⟨467, true, (191713/1000000)⟩, ⟨258, true, (146503/250000)⟩, ⟨568, true, (67427/250000)⟩, ⟨258, true, (283579/500000)⟩, ⟨578, true, (179509/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨678, true, (48361/200000)⟩, ⟨345, true, (193067/1000000)⟩, ⟨258, true, (146503/250000)⟩, ⟨456, false, (103979/500000)⟩, ⟨568, false, (311207/1000000)⟩, ⟨246, true, (188781/1000000)⟩, ⟨246, false, (220513/1000000)⟩, ⟨127, true, (358359/1000000)⟩, ⟨368, true, (65123/500000)⟩, ⟨356, true, (83777/500000)⟩, ⟨236, true, (36397/250000)⟩, ⟨145, true, (56893/200000)⟩, ⟨137, true, (236519/500000)⟩, ⟨135, true, (23693/31250)⟩, ⟨25, true, (58209/125000)⟩, ⟨237, false, (8329/15625)⟩, ⟨134, false, (718859/1000000)⟩, ⟨123, true, (6277/15625)⟩, ⟨23, false, (249/1000)⟩, ⟨35, false, (220/251)⟩, ⟨458, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 4, 9, 16, 18, 34, 36, 41, 42, 48, 50, 51, 52, 56, 67, 68, 69, 72, 75, 77, 82] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 156, [17, 0, 12, 21, 7, 8, 15], ⟨168, true, (352321/1000000)⟩⟩, ⟨.polynomial 85, [17, 5, 2, 0, 12, 9, 14], ⟨468, false, (39121/250000)⟩⟩, ⟨.polynomial 86, [20, 16, 21], ⟨235, false, (659823/1000000)⟩⟩, ⟨.polynomial 30, [0, 13, 12], ⟨256, false, (346681/1000000)⟩⟩, ⟨.polynomial 157, [9, 0, 7], ⟨245, false, (182929/500000)⟩⟩, ⟨.polynomial 158, [0, 7, 25], ⟨248, true, (156577/500000)⟩⟩, ⟨.polynomial 159, [0, 27, 4], ⟨246, true, (24967/100000)⟩⟩]
def state56 : List Endpoint := [⟨246, true, (24967/100000)⟩, ⟨248, true, (156577/500000)⟩, ⟨245, false, (182929/500000)⟩, ⟨256, false, (346681/1000000)⟩, ⟨235, false, (659823/1000000)⟩, ⟨468, false, (39121/250000)⟩, ⟨168, true, (352321/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBPR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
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
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  exact false_of_endpoints (index := areaIndex (2,4,6))
    (l := 0) (u := 13) (low := (24967/100000)) (high := (220513/1000000))
    hstate56 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : False := by
  have hbox := BoundsRpmmmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmpmpp
