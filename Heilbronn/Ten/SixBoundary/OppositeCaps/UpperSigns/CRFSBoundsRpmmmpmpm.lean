module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRFSBoundsRpmmmp

/-! The scalar contradiction of the CR/FS route BoundsRpmmmpmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.BoundsRpmmmpmpm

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

open UpperSigns.CR_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (8,9,7) false, Bracket.fact (6,9,8) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,9,0) true, Bracket.fact (5,6,2) false, Bracket.fact (6,9,4) false, Bracket.fact (7,2,4) true, Bracket.fact (7,2,9) false, Bracket.fact (3,7,5) false, Bracket.fact (6,2,1) false, Bracket.fact (6,2,9) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (6,0,4) false, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRpmmmp.Stage0.terminalBox.Holds (coords a h b c e f X))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-23761574033/690250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((48081213267/627500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (2,1,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  let tb10 := (Bracket.fact (3,7,5) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,2,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (6,0,4) false) :: tb2
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central false, .hull 4, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central false, .hull 3, .hull 4, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩]) ht2 (by rfl)
  let tb18 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,2,4) true) :: (Bracket.fact (7,2,9) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .hull 5, .central true, .hull 3, false, true⟩, ⟨4, .central false, .hull 2, .hull 5, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht10 (by rfl)
  let tb19 := (Bracket.fact (6,9,8) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht18 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (8,9,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 6) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,3,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (8,9,7) false
    exact h
  let tb20 := (Bracket.fact (8,9,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmp.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (44601930313/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((44601930313/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((31657/55000))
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
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [[(-1,[124, 268]), (-1,[246, 128]), (1,[248, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,0,2,5,8⟩
def clause : Clause := [[(-1,[24, 458]), (-1,[45, 248]), (1,[48, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (-1,[124, 347]), (1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (-1,[357, 14]), (-1,[57, 134]), (1,[37, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 5 7 0 2 4 8
def clause : Clause := [[(1,[24, 578]), (-1,[248, 57]), (-1,[48, 257]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 6 8 0 2 4 5
def clause : Clause := [[(1,[24, 568]), (-1,[245, 68]), (-1,[45, 268]), (-1,[25, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C14

namespace C15
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C15

namespace C16
def terms : SignedPoly := earSupportTerms (8,4,5,0,2) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C16

namespace C17
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 6 2 4 1 7
def clause : Clause := [[(-1,[124, 367]), (-1,[147, 236]), (-1,[127, 346]), (1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.supportPent (8,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨8,0,2,5,6⟩
def clause : Clause := [[(1,[28, 568]), (-1,[58, 268]), (-1,[68, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 9 2 5 1 8
def clause : Clause := [[(-1,[125, 789]), (1,[158, 279]), (-1,[128, 579]), (-1,[258, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    signed_clause hs C14.terms (by simpa [C14.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C15.terms (by
      have h := p.upper_area.1
      norm_num [C15.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 8 4 5 0 2 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,0,2) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [71, 49, 69, 51, 8], ⟨24, true, (85997/500000)⟩⟩, ⟨.polynomial 1, [52, 46, 51, 48, 10], ⟨126, true, (99119/1000000)⟩⟩, ⟨.polynomial 2, [1, 31, 67, 51, 12], ⟨48, true, (67997/500000)⟩⟩, ⟨.polynomial 3, [58, 31, 54, 44, 9], ⟨247, true, (164701/1000000)⟩⟩, ⟨.polynomial 4, [55, 65, 32, 76, 0, 66, 17], ⟨127, true, (117007/1000000)⟩⟩, ⟨.polynomial 5, [48, 66, 33, 72, 46, 67, 18], ⟨137, true, (38003/250000)⟩⟩, ⟨.polynomial 6, [78, 34, 54, 70, 67, 57, 8], ⟨27, true, (128681/1000000)⟩⟩, ⟨.polynomial 7, [74, 35, 45, 71, 68, 50, 9], ⟨37, true, (152177/1000000)⟩⟩]
def state0 : List Endpoint := [⟨37, true, (152177/1000000)⟩, ⟨27, true, (128681/1000000)⟩, ⟨137, true, (38003/250000)⟩, ⟨127, true, (117007/1000000)⟩, ⟨247, true, (164701/1000000)⟩, ⟨48, true, (67997/500000)⟩, ⟨126, true, (99119/1000000)⟩, ⟨24, true, (85997/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [41, 33, 27, 47, 40, 34, 9], ⟨379, true, (54427/500000)⟩⟩, ⟨.polynomial 9, [58, 70, 6, 57, 78, 39, 27], ⟨578, true, (46769/500000)⟩⟩, ⟨.polynomial 10, [62, 67, 75, 55, 82, 37, 28], ⟨568, true, (3027/31250)⟩⟩, ⟨.polynomial 11, [4, 72, 59], ⟨25, true, (314681/1000000)⟩⟩, ⟨.polynomial 12, [60, 7, 38], ⟨125, true, (303007/1000000)⟩⟩, ⟨.polynomial 13, [11, 58, 35], ⟨128, true, (285119/1000000)⟩⟩, ⟨.polynomial 14, [69], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 15, [46], ⟨134, false, (721/1000)⟩⟩]
def state1 : List Endpoint := [⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨128, true, (285119/1000000)⟩, ⟨125, true, (303007/1000000)⟩, ⟨25, true, (314681/1000000)⟩, ⟨568, true, (3027/31250)⟩, ⟨578, true, (46769/500000)⟩, ⟨379, true, (54427/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [33, 64, 77, 9, 13, 65, 45], ⟨478, true, (15483/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,5, false⟩, [33, 62, 74, 87, 34, 29], ⟨56, false, (352371/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [34, 63, 75, 88, 83, 70, 47], ⟨456, true, (66993/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [34, 57, 80, 11, 33, 23], ⟨378, false, (51451/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [34, 54, 77, 86, 83, 61, 3], ⟨467, true, (128039/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [34, 51, 82, 84, 78, 48, 10], ⟨678, true, (1169/12500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,4, true⟩, [4, 46, 80, 83, 40, 32, 72], ⟨247, false, (586673/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [34, 65, 73, 77, 10, 62, 54], ⟨156, true, (302873/1000000)⟩⟩]
def state2 : List Endpoint := [⟨156, true, (302873/1000000)⟩, ⟨247, false, (586673/1000000)⟩, ⟨678, true, (1169/12500)⟩, ⟨467, true, (128039/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨456, true, (66993/500000)⟩, ⟨56, false, (352371/500000)⟩, ⟨478, true, (15483/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [29, 50, 18, 62, 97, 12, 95], ⟨27, true, (65723/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [28, 48, 16, 63, 10, 12, 71], ⟨127, true, (146331/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [6, 4, 60, 61, 99, 1, 95], ⟨26, true, (133569/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,1, true⟩, [7, 5, 61, 62, 12, 1, 13], ⟨126, true, (48883/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [30, 54, 56, 58, 35, 12], ⟨347, false, (36313/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [31, 55, 57, 59, 56, 18, 51], ⟨678, true, (11703/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [30, 49, 53, 20, 18, 99, 98], ⟨27, true, (73277/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [31, 50, 54, 21, 70, 68, 67], ⟨137, true, (16097/100000)⟩⟩]
def state3 : List Endpoint := [⟨137, true, (16097/100000)⟩, ⟨27, true, (73277/500000)⟩, ⟨678, true, (11703/125000)⟩, ⟨347, false, (36313/62500)⟩, ⟨126, true, (48883/250000)⟩, ⟨26, true, (133569/1000000)⟩, ⟨127, true, (146331/1000000)⟩, ⟨27, true, (65723/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨137, true, (16097/100000)⟩, ⟨27, true, (73277/500000)⟩, ⟨678, true, (11703/125000)⟩, ⟨347, false, (36313/62500)⟩, ⟨126, true, (48883/250000)⟩, ⟨26, true, (133569/1000000)⟩, ⟨127, true, (146331/1000000)⟩, ⟨156, true, (302873/1000000)⟩, ⟨247, false, (586673/1000000)⟩, ⟨467, true, (128039/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨456, true, (66993/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨578, true, (46769/500000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 16, 17, 22, 32, 33, 34, 41, 43, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 66, 67, 71, 72, 74, 75, 76, 77, 78, 80, 81, 82, 83, 85, 86, 87, 88, 89, 91, 92, 93, 95, 97, 98, 100, 103, 105] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [15, 25, 29, 14, 7, 28, 27], ⟨167, true, (120569/1000000)⟩⟩, ⟨.polynomial 16, [48, 23], ⟨48, true, (192177/1000000)⟩⟩, ⟨.polynomial 17, [3, 59, 48], ⟨25, true, (166277/500000)⟩⟩, ⟨.polynomial 18, [8, 57, 47], ⟨28, true, (319569/1000000)⟩⟩, ⟨.polynomial 19, [50, 10, 35], ⟨125, true, (332331/1000000)⟩⟩, ⟨.polynomial 20, [9, 49, 33], ⟨128, true, (95383/250000)⟩⟩, ⟨.polynomial 21, [47, 44, 15], ⟨347, true, (314039/1000000)⟩⟩, ⟨.polynomial 22, [49, 45, 48, 7, 10], ⟨136, true, (93701/1000000)⟩⟩]
def state4 : List Endpoint := [⟨136, true, (93701/1000000)⟩, ⟨347, true, (314039/1000000)⟩, ⟨128, true, (95383/250000)⟩, ⟨125, true, (332331/1000000)⟩, ⟨28, true, (319569/1000000)⟩, ⟨25, true, (166277/500000)⟩, ⟨48, true, (192177/1000000)⟩, ⟨167, true, (120569/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 23, [60, 44, 57, 51, 20], ⟨245, true, (22583/125000)⟩⟩, ⟨.polynomial 24, [0, 1, 20, 22, 57, 48, 21], ⟨256, true, (130071/1000000)⟩⟩, ⟨.polynomial 25, [59, 48, 43, 61, 16, 51, 18], ⟨136, true, (52609/500000)⟩⟩, ⟨.polynomial 9, [58, 68, 9, 57, 7, 46, 35], ⟨578, true, (53289/500000)⟩⟩, ⟨.polynomial 26, [64, 11, 61, 50, 25, 21, 24], ⟨267, true, (75473/500000)⟩⟩, ⟨.polynomial 10, [4, 67, 72, 57, 10, 45, 37], ⟨568, true, (106777/1000000)⟩⟩, ⟨.polynomial 27, [4, 58, 0], ⟨258, true, (41231/125000)⟩⟩, ⟨.polynomial 28, [2, 59, 17], ⟨278, true, (33757/100000)⟩⟩]
def state5 : List Endpoint := [⟨278, true, (33757/100000)⟩, ⟨258, true, (41231/125000)⟩, ⟨568, true, (106777/1000000)⟩, ⟨267, true, (75473/500000)⟩, ⟨578, true, (53289/500000)⟩, ⟨136, true, (52609/500000)⟩, ⟨256, true, (130071/1000000)⟩, ⟨245, true, (22583/125000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 29, [0, 38], ⟨78, true, (147639/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [40, 63, 74, 18, 15, 64, 51], ⟨478, true, (32859/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [40, 62, 72, 23, 77, 9, 52], ⟨456, true, (137217/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [40, 56, 73, 79, 77, 12, 1], ⟨467, true, (33731/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [40, 55, 77, 78, 74, 52, 6], ⟨678, true, (11857/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [24, 1, 59, 62, 34, 70, 27], ⟨126, true, (55413/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [32, 1, 59, 60, 85, 23, 18], ⟨26, true, (143633/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [38, 48, 52, 11, 20, 19, 84], ⟨27, true, (154231/1000000)⟩⟩]
def state6 : List Endpoint := [⟨27, true, (154231/1000000)⟩, ⟨26, true, (143633/1000000)⟩, ⟨126, true, (55413/250000)⟩, ⟨678, true, (11857/125000)⟩, ⟨467, true, (33731/250000)⟩, ⟨456, true, (137217/1000000)⟩, ⟨478, true, (32859/250000)⟩, ⟨78, true, (147639/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [39, 49, 53, 12, 19, 18, 69], ⟨127, true, (81171/500000)⟩⟩, ⟨.polynomial 17, [1, 82, 71], ⟨25, true, (340231/1000000)⟩⟩, ⟨.polynomial 18, [3, 80, 70], ⟨28, true, (329633/1000000)⟩⟩, ⟨.polynomial 30, [84, 10, 15], ⟨58, true, (347217/1000000)⟩⟩, ⟨.polynomial 19, [74, 3, 59], ⟨125, true, (174171/500000)⟩⟩, ⟨.polynomial 20, [7, 73, 57], ⟨128, true, (101913/250000)⟩⟩, ⟨.polynomial 21, [71, 68, 10], ⟨347, true, (80231/250000)⟩⟩, ⟨.polynomial 31, [3, 75, 85, 16, 53], ⟨568, true, (109397/1000000)⟩⟩]
def state7 : List Endpoint := [⟨568, true, (109397/1000000)⟩, ⟨347, true, (80231/250000)⟩, ⟨128, true, (101913/250000)⟩, ⟨125, true, (174171/500000)⟩, ⟨58, true, (347217/1000000)⟩, ⟨28, true, (329633/1000000)⟩, ⟨25, true, (340231/1000000)⟩, ⟨127, true, (81171/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨568, true, (109397/1000000)⟩, ⟨347, true, (80231/250000)⟩, ⟨128, true, (101913/250000)⟩, ⟨125, true, (174171/500000)⟩, ⟨28, true, (329633/1000000)⟩, ⟨25, true, (340231/1000000)⟩, ⟨127, true, (81171/500000)⟩, ⟨27, true, (154231/1000000)⟩, ⟨26, true, (143633/1000000)⟩, ⟨456, true, (137217/1000000)⟩, ⟨478, true, (32859/250000)⟩, ⟨78, true, (147639/1000000)⟩, ⟨136, true, (52609/500000)⟩, ⟨245, true, (22583/125000)⟩, ⟨48, true, (192177/1000000)⟩, ⟨347, false, (36313/62500)⟩, ⟨247, false, (586673/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 5, 6, 7, 8, 9, 13, 14, 15, 21, 23, 30, 35, 40, 42, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 24, [13, 12, 9, 19, 49, 42, 18], ⟨256, true, (134207/1000000)⟩⟩, ⟨.polynomial 25, [51, 42, 38, 53, 7, 45, 17], ⟨136, true, (26939/250000)⟩⟩, ⟨.polynomial 9, [50, 60, 16, 49, 6, 40, 30], ⟨578, true, (21587/200000)⟩⟩, ⟨.polynomial 32, [61, 14, 0], ⟨58, true, (174287/500000)⟩⟩, ⟨.polynomial 27, [3, 49, 4], ⟨258, true, (84151/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [32, 50, 60, 13, 1, 0], ⟨568, true, (27677/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [32, 46, 61, 66, 65, 7, 16], ⟨467, true, (136037/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [32, 45, 65, 66, 62, 43, 1], ⟨678, true, (47693/500000)⟩⟩]
def state8 : List Endpoint := [⟨678, true, (47693/500000)⟩, ⟨467, true, (136037/1000000)⟩, ⟨568, true, (27677/250000)⟩, ⟨258, true, (84151/250000)⟩, ⟨58, true, (174287/500000)⟩, ⟨578, true, (21587/200000)⟩, ⟨136, true, (26939/250000)⟩, ⟨256, true, (134207/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [23, 1, 49, 52, 27, 58, 14], ⟨126, true, (46321/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [26, 1, 49, 50, 72, 16, 13], ⟨26, true, (3671/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [32, 45, 47, 48, 24, 6, 67], ⟨78, true, (150319/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [33, 46, 48, 49, 47, 5, 43], ⟨678, true, (95861/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [32, 41, 45, 9, 17, 16, 73], ⟨27, true, (78281/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [33, 42, 46, 10, 16, 15, 59], ⟨127, true, (41969/250000)⟩⟩, ⟨.polynomial 17, [1, 72, 61], ⟨25, true, (171281/500000)⟩⟩, ⟨.polynomial 18, [5, 70, 60], ⟨28, true, (8321/25000)⟩⟩]
def state9 : List Endpoint := [⟨28, true, (8321/25000)⟩, ⟨25, true, (171281/500000)⟩, ⟨127, true, (41969/250000)⟩, ⟨27, true, (78281/500000)⟩, ⟨678, true, (95861/1000000)⟩, ⟨78, true, (150319/1000000)⟩, ⟨26, true, (3671/25000)⟩, ⟨126, true, (46321/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 30, [74, 5, 13], ⟨58, true, (175627/500000)⟩⟩, ⟨.polynomial 19, [64, 3, 52], ⟨125, true, (88469/250000)⟩⟩, ⟨.polynomial 33, [17, 63, 12], ⟨258, true, (67583/200000)⟩⟩, ⟨.polynomial 20, [10, 64, 51], ⟨128, true, (83521/200000)⟩⟩, ⟨.polynomial 21, [64, 61, 13], ⟨347, true, (322037/1000000)⟩⟩, ⟨.polynomial 31, [4, 66, 76, 2, 48], ⟨568, true, (13919/125000)⟩⟩, ⟨.polynomial 24, [35, 20, 31, 41, 71, 64, 40], ⟨256, true, (134843/1000000)⟩⟩, ⟨.polynomial 25, [73, 64, 60, 75, 9, 67, 39], ⟨136, true, (108633/1000000)⟩⟩]
def state10 : List Endpoint := [⟨136, true, (108633/1000000)⟩, ⟨256, true, (134843/1000000)⟩, ⟨568, true, (13919/125000)⟩, ⟨347, true, (322037/1000000)⟩, ⟨128, true, (83521/200000)⟩, ⟨258, true, (67583/200000)⟩, ⟨125, true, (88469/250000)⟩, ⟨58, true, (175627/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 9, [72, 82, 38, 71, 8, 62, 52], ⟨578, true, (108367/1000000)⟩⟩, ⟨.polynomial 32, [83, 14, 0], ⟨58, true, (175843/500000)⟩⟩, ⟨.polynomial 27, [3, 71, 4], ⟨258, true, (67839/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [54, 72, 82, 17, 1, 0], ⟨568, true, (111629/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [54, 68, 83, 88, 87, 7, 38], ⟨467, true, (136217/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [44, 0, 70, 73, 48, 79, 15], ⟨126, true, (14687/62500)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [47, 18, 70, 71, 93, 17, 14], ⟨26, true, (147841/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [53, 66, 68, 69, 45, 5, 88], ⟨78, true, (150821/1000000)⟩⟩]
def state11 : List Endpoint := [⟨78, true, (150821/1000000)⟩, ⟨26, true, (147841/1000000)⟩, ⟨126, true, (14687/62500)⟩, ⟨467, true, (136217/1000000)⟩, ⟨568, true, (111629/1000000)⟩, ⟨258, true, (67839/200000)⟩, ⟨58, true, (175843/500000)⟩, ⟨578, true, (108367/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨78, true, (150821/1000000)⟩, ⟨26, true, (147841/1000000)⟩, ⟨126, true, (14687/62500)⟩, ⟨467, true, (136217/1000000)⟩, ⟨568, true, (111629/1000000)⟩, ⟨578, true, (108367/1000000)⟩, ⟨136, true, (108633/1000000)⟩, ⟨256, true, (134843/1000000)⟩, ⟨128, true, (83521/200000)⟩, ⟨125, true, (88469/250000)⟩, ⟨28, true, (8321/25000)⟩, ⟨25, true, (171281/500000)⟩, ⟨456, true, (137217/1000000)⟩, ⟨478, true, (32859/250000)⟩, ⟨245, true, (22583/125000)⟩, ⟨48, true, (192177/1000000)⟩, ⟨347, false, (36313/62500)⟩, ⟨247, false, (586673/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 7, 8, 9, 12, 14, 16, 17, 41, 42, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [23, 35, 37, 38, 36, 4, 32], ⟨678, true, (96009/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [22, 30, 34, 6, 12, 11, 62], ⟨27, true, (157289/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [23, 31, 35, 7, 11, 10, 48], ⟨127, true, (169911/1000000)⟩⟩, ⟨.polynomial 17, [1, 61, 50], ⟨25, true, (343289/1000000)⟩⟩, ⟨.polynomial 18, [5, 59, 49], ⟨28, true, (333841/1000000)⟩⟩, ⟨.polynomial 30, [63, 5, 10], ⟨58, true, (88047/250000)⟩⟩, ⟨.polynomial 19, [53, 3, 41], ⟨125, true, (355911/1000000)⟩⟩, ⟨.polynomial 33, [14, 52, 11], ⟨258, true, (21217/62500)⟩⟩]
def state12 : List Endpoint := [⟨258, true, (21217/62500)⟩, ⟨125, true, (355911/1000000)⟩, ⟨58, true, (88047/250000)⟩, ⟨28, true, (333841/1000000)⟩, ⟨25, true, (343289/1000000)⟩, ⟨127, true, (169911/1000000)⟩, ⟨27, true, (157289/1000000)⟩, ⟨678, true, (96009/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 20, [10, 53, 40], ⟨128, true, (6578/15625)⟩⟩, ⟨.polynomial 21, [53, 50, 12], ⟨347, true, (322217/1000000)⟩⟩, ⟨.polynomial 31, [4, 55, 65, 2, 37], ⟨568, true, (22351/200000)⟩⟩, ⟨.polynomial 24, [25, 17, 23, 31, 60, 53, 30], ⟨256, true, (135063/1000000)⟩⟩, ⟨.polynomial 25, [62, 53, 49, 64, 9, 56, 29], ⟨136, true, (27239/250000)⟩⟩, ⟨.polynomial 9, [61, 71, 28, 60, 8, 51, 41], ⟨578, true, (54251/500000)⟩⟩, ⟨.polynomial 32, [72, 14, 0], ⟨58, true, (352323/1000000)⟩⟩, ⟨.polynomial 27, [3, 60, 4], ⟨258, true, (169909/500000)⟩⟩]
def state13 : List Endpoint := [⟨258, true, (169909/500000)⟩, ⟨58, true, (352323/1000000)⟩, ⟨578, true, (54251/500000)⟩, ⟨136, true, (27239/250000)⟩, ⟨256, true, (135063/1000000)⟩, ⟨568, true, (22351/200000)⟩, ⟨347, true, (322217/1000000)⟩, ⟨128, true, (6578/15625)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [43, 61, 71, 17, 1, 0], ⟨568, true, (111833/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [43, 57, 72, 77, 76, 7, 30], ⟨467, true, (68123/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [34, 0, 59, 62, 38, 68, 15], ⟨126, true, (23623/100000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [37, 18, 59, 60, 82, 17, 14], ⟨26, true, (148153/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [43, 55, 57, 58, 35, 5, 77], ⟨78, true, (37731/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [44, 56, 58, 59, 57, 4, 53], ⟨678, true, (48021/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [43, 51, 55, 8, 18, 17, 83], ⟨27, true, (39379/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [44, 52, 56, 9, 16, 14, 69], ⟨127, true, (170623/1000000)⟩⟩]
def state14 : List Endpoint := [⟨127, true, (170623/1000000)⟩, ⟨27, true, (39379/250000)⟩, ⟨678, true, (48021/500000)⟩, ⟨78, true, (37731/250000)⟩, ⟨26, true, (148153/1000000)⟩, ⟨126, true, (23623/100000)⟩, ⟨467, true, (68123/500000)⟩, ⟨568, true, (111833/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 17, [1, 82, 71], ⟨25, true, (85879/250000)⟩⟩, ⟨.polynomial 18, [5, 80, 70], ⟨28, true, (334153/1000000)⟩⟩, ⟨.polynomial 30, [84, 5, 12], ⟨58, true, (176213/500000)⟩⟩, ⟨.polynomial 19, [74, 3, 62], ⟨125, true, (356623/1000000)⟩⟩, ⟨.polynomial 33, [16, 73, 11], ⟨258, true, (42487/125000)⟩⟩, ⟨.polynomial 20, [10, 74, 61], ⟨128, true, (42223/100000)⟩⟩, ⟨.polynomial 21, [74, 71, 12], ⟨347, true, (161123/500000)⟩⟩, ⟨.polynomial 31, [4, 76, 86, 2, 58], ⟨568, true, (55931/500000)⟩⟩]
def state15 : List Endpoint := [⟨568, true, (55931/500000)⟩, ⟨347, true, (161123/500000)⟩, ⟨128, true, (42223/100000)⟩, ⟨258, true, (42487/125000)⟩, ⟨125, true, (356623/1000000)⟩, ⟨58, true, (176213/500000)⟩, ⟨28, true, (334153/1000000)⟩, ⟨25, true, (85879/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨568, true, (55931/500000)⟩, ⟨347, true, (161123/500000)⟩, ⟨128, true, (42223/100000)⟩, ⟨125, true, (356623/1000000)⟩, ⟨28, true, (334153/1000000)⟩, ⟨25, true, (85879/250000)⟩, ⟨127, true, (170623/1000000)⟩, ⟨27, true, (39379/250000)⟩, ⟨678, true, (48021/500000)⟩, ⟨78, true, (37731/250000)⟩, ⟨26, true, (148153/1000000)⟩, ⟨136, true, (27239/250000)⟩, ⟨456, true, (137217/1000000)⟩, ⟨478, true, (32859/250000)⟩, ⟨245, true, (22583/125000)⟩, ⟨48, true, (192177/1000000)⟩, ⟨347, false, (36313/62500)⟩, ⟨247, false, (586673/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 4, 6, 7, 8, 9, 10, 11, 12, 19, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 24, [14, 11, 12, 20, 49, 42, 19], ⟨256, true, (16893/125000)⟩⟩, ⟨.polynomial 25, [51, 42, 38, 53, 7, 45, 18], ⟨136, true, (27267/250000)⟩⟩, ⟨.polynomial 9, [50, 60, 17, 49, 6, 40, 30], ⟨578, true, (1696/15625)⟩⟩, ⟨.polynomial 32, [61, 12, 0], ⟨58, true, (88117/250000)⟩⟩, ⟨.polynomial 27, [3, 49, 4], ⟨258, true, (170003/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [32, 50, 60, 15, 1, 0], ⟨568, true, (55943/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [32, 46, 61, 66, 65, 7, 19], ⟨467, true, (109/800)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [23, 0, 48, 51, 27, 57, 13], ⟨126, true, (118331/500000)⟩⟩]
def state16 : List Endpoint := [⟨126, true, (118331/500000)⟩, ⟨467, true, (109/800)⟩, ⟨568, true, (55943/500000)⟩, ⟨258, true, (170003/500000)⟩, ⟨58, true, (88117/250000)⟩, ⟨578, true, (1696/15625)⟩, ⟨136, true, (27267/250000)⟩, ⟨256, true, (16893/125000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [26, 16, 48, 49, 71, 15, 12], ⟨26, true, (148251/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [32, 44, 46, 47, 24, 5, 66], ⟨78, true, (37737/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [33, 45, 47, 48, 46, 4, 42], ⟨678, true, (96051/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [32, 40, 44, 8, 16, 15, 72], ⟨27, true, (157587/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [33, 41, 45, 9, 15, 14, 58], ⟨127, true, (170879/1000000)⟩⟩, ⟨.polynomial 17, [1, 71, 60], ⟨25, true, (343587/1000000)⟩⟩, ⟨.polynomial 18, [5, 69, 59], ⟨28, true, (334251/1000000)⟩⟩, ⟨.polynomial 30, [73, 5, 12], ⟨58, true, (88123/250000)⟩⟩]
def state17 : List Endpoint := [⟨58, true, (88123/250000)⟩, ⟨28, true, (334251/1000000)⟩, ⟨25, true, (343587/1000000)⟩, ⟨127, true, (170879/1000000)⟩, ⟨27, true, (157587/1000000)⟩, ⟨678, true, (96051/1000000)⟩, ⟨78, true, (37737/250000)⟩, ⟨26, true, (148251/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 19, [63, 3, 51], ⟨125, true, (356879/1000000)⟩⟩, ⟨.polynomial 33, [16, 62, 11], ⟨258, true, (34003/100000)⟩⟩, ⟨.polynomial 20, [10, 63, 50], ⟨128, true, (211331/500000)⟩⟩, ⟨.polynomial 21, [63, 60, 12], ⟨347, true, (1289/4000)⟩⟩, ⟨.polynomial 31, [4, 65, 75, 2, 47], ⟨568, true, (55947/500000)⟩⟩, ⟨.polynomial 24, [35, 19, 33, 41, 70, 63, 40], ⟨256, true, (33793/250000)⟩⟩, ⟨.polynomial 25, [72, 63, 59, 74, 9, 66, 39], ⟨136, true, (109109/1000000)⟩⟩, ⟨.polynomial 9, [71, 81, 38, 70, 8, 61, 51], ⟨578, true, (108557/1000000)⟩⟩]
def state18 : List Endpoint := [⟨578, true, (108557/1000000)⟩, ⟨136, true, (109109/1000000)⟩, ⟨256, true, (33793/250000)⟩, ⟨568, true, (55947/500000)⟩, ⟨347, true, (1289/4000)⟩, ⟨128, true, (211331/500000)⟩, ⟨258, true, (34003/100000)⟩, ⟨125, true, (356879/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 32, [82, 14, 0], ⟨58, true, (70501/200000)⟩⟩, ⟨.polynomial 27, [3, 70, 4], ⟨258, true, (170033/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [53, 71, 81, 17, 1, 0], ⟨568, true, (55951/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [53, 67, 82, 87, 86, 7, 40], ⟨467, true, (136251/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [44, 0, 69, 72, 48, 78, 15], ⟨126, true, (236817/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [47, 18, 69, 70, 92, 17, 14], ⟨26, true, (148281/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [53, 65, 67, 68, 45, 5, 87], ⟨78, true, (75477/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [54, 66, 68, 69, 67, 4, 63], ⟨678, true, (48027/500000)⟩⟩]
def state19 : List Endpoint := [⟨678, true, (48027/500000)⟩, ⟨78, true, (75477/500000)⟩, ⟨26, true, (148281/1000000)⟩, ⟨126, true, (236817/1000000)⟩, ⟨467, true, (136251/1000000)⟩, ⟨568, true, (55951/500000)⟩, ⟨258, true, (170033/500000)⟩, ⟨58, true, (70501/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨678, true, (48027/500000)⟩, ⟨78, true, (75477/500000)⟩, ⟨26, true, (148281/1000000)⟩, ⟨126, true, (236817/1000000)⟩, ⟨467, true, (136251/1000000)⟩, ⟨568, true, (55951/500000)⟩, ⟨578, true, (108557/1000000)⟩, ⟨136, true, (109109/1000000)⟩, ⟨256, true, (33793/250000)⟩, ⟨128, true, (211331/500000)⟩, ⟨125, true, (356879/1000000)⟩, ⟨28, true, (334251/1000000)⟩, ⟨25, true, (343587/1000000)⟩, ⟨456, true, (137217/1000000)⟩, ⟨245, true, (22583/125000)⟩, ⟨48, true, (192177/1000000)⟩, ⟨347, false, (36313/62500)⟩, ⟨247, false, (586673/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 8, 9, 10, 13, 15, 17, 18, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 93, 94, 95] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [21, 28, 32, 6, 12, 11, 58], ⟨27, true, (157609/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [22, 29, 33, 7, 11, 10, 46], ⟨127, true, (170969/1000000)⟩⟩, ⟨.polynomial 17, [1, 59, 48], ⟨25, true, (343609/1000000)⟩⟩, ⟨.polynomial 18, [5, 57, 47], ⟨28, true, (334281/1000000)⟩⟩, ⟨.polynomial 30, [61, 5, 10], ⟨58, true, (352511/1000000)⟩⟩, ⟨.polynomial 19, [51, 3, 39], ⟨125, true, (356969/1000000)⟩⟩, ⟨.polynomial 33, [14, 50, 11], ⟨258, true, (170037/500000)⟩⟩, ⟨.polynomial 20, [10, 51, 38], ⟨128, true, (422817/1000000)⟩⟩]
def state20 : List Endpoint := [⟨128, true, (422817/1000000)⟩, ⟨258, true, (170037/500000)⟩, ⟨125, true, (356969/1000000)⟩, ⟨58, true, (352511/1000000)⟩, ⟨28, true, (334281/1000000)⟩, ⟨25, true, (343609/1000000)⟩, ⟨127, true, (170969/1000000)⟩, ⟨27, true, (157609/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 31, [3, 52, 62, 1, 34], ⟨568, true, (3497/31250)⟩⟩, ⟨.polynomial 24, [23, 16, 22, 29, 57, 50, 28], ⟨256, true, (67591/500000)⟩⟩, ⟨.polynomial 25, [59, 50, 46, 61, 8, 53, 27], ⟨136, true, (109123/1000000)⟩⟩, ⟨.polynomial 9, [58, 68, 26, 57, 7, 48, 38], ⟨578, true, (108561/1000000)⟩⟩, ⟨.polynomial 32, [69, 13, 0], ⟨58, true, (70503/200000)⟩⟩, ⟨.polynomial 27, [3, 57, 4], ⟨258, true, (170043/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [40, 58, 68, 16, 1, 0], ⟨568, true, (111907/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [31, 19, 55, 58, 35, 64, 13], ⟨126, true, (236871/1000000)⟩⟩]
def state21 : List Endpoint := [⟨126, true, (236871/1000000)⟩, ⟨568, true, (111907/1000000)⟩, ⟨258, true, (170043/500000)⟩, ⟨58, true, (70503/200000)⟩, ⟨578, true, (108561/1000000)⟩, ⟨136, true, (109123/1000000)⟩, ⟨256, true, (67591/500000)⟩, ⟨568, true, (3497/31250)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [34, 16, 55, 56, 76, 15, 12], ⟨26, true, (14829/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [40, 51, 53, 54, 32, 4, 73], ⟨78, true, (30191/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [39, 46, 50, 6, 15, 14, 76], ⟨27, true, (9851/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [40, 47, 51, 7, 13, 11, 64], ⟨127, true, (85501/500000)⟩⟩, ⟨.polynomial 18, [3, 74, 64], ⟨28, true, (33429/100000)⟩⟩, ⟨.polynomial 30, [78, 3, 9], ⟨58, true, (88129/250000)⟩⟩, ⟨.polynomial 19, [68, 2, 56], ⟨125, true, (178501/500000)⟩⟩, ⟨.polynomial 33, [13, 67, 8], ⟨258, true, (340089/1000000)⟩⟩]
def state22 : List Endpoint := [⟨258, true, (340089/1000000)⟩, ⟨125, true, (178501/500000)⟩, ⟨58, true, (88129/250000)⟩, ⟨28, true, (33429/100000)⟩, ⟨127, true, (85501/500000)⟩, ⟨27, true, (9851/62500)⟩, ⟨78, true, (30191/200000)⟩, ⟨26, true, (14829/100000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 20, [8, 68, 55], ⟨128, true, (422871/1000000)⟩⟩, ⟨.polynomial 31, [3, 69, 79, 1, 51], ⟨568, true, (27977/250000)⟩⟩, ⟨.polynomial 24, [40, 15, 39, 46, 74, 67, 45], ⟨256, true, (27037/200000)⟩⟩, ⟨.polynomial 9, [74, 84, 42, 73, 6, 64, 54], ⟨578, true, (54281/500000)⟩⟩, ⟨.polynomial 27, [1, 72, 2], ⟨258, true, (340093/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [54, 72, 77, 80, 6, 70, 67], ⟨156, true, (155241/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [46, 34, 70, 73, 50, 79, 10], ⟨126, true, (236891/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [49, 31, 70, 71, 91, 12, 10], ⟨26, true, (148293/1000000)⟩⟩]
def state23 : List Endpoint := [⟨26, true, (148293/1000000)⟩, ⟨126, true, (236891/1000000)⟩, ⟨156, true, (155241/500000)⟩, ⟨258, true, (340093/1000000)⟩, ⟨578, true, (54281/500000)⟩, ⟨256, true, (27037/200000)⟩, ⟨568, true, (27977/250000)⟩, ⟨128, true, (422871/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨26, true, (148293/1000000)⟩, ⟨126, true, (236891/1000000)⟩, ⟨156, true, (155241/500000)⟩, ⟨258, true, (340093/1000000)⟩, ⟨578, true, (54281/500000)⟩, ⟨128, true, (422871/1000000)⟩, ⟨125, true, (178501/500000)⟩, ⟨467, true, (136251/1000000)⟩, ⟨48, true, (192177/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 7, 9, 36, 47, 51, 52, 53, 54, 56, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 91] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [11, 15, 19, 4, 6, 5, 29], ⟨127, true, (171013/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [12, 16, 20, 5, 3, 19, 18], ⟨167, true, (121569/1000000)⟩⟩, ⟨.polynomial 18, [2, 40, 30], ⟨28, true, (334293/1000000)⟩⟩, ⟨.polynomial 19, [33, 2, 24], ⟨125, true, (357013/1000000)⟩⟩, ⟨.polynomial 20, [5, 32, 22], ⟨128, true, (422891/1000000)⟩⟩, ⟨.polynomial 9, [36, 45, 13, 35, 2, 29, 19], ⟨578, true, (108563/1000000)⟩⟩, ⟨.polynomial 26, [42, 4, 39, 31, 16, 13, 15], ⟨267, true, (154511/1000000)⟩⟩, ⟨.polynomial 34, [3, 22, 2, 26, 10, 23, 19], ⟨279, true, (62049/500000)⟩⟩]
def state24 : List Endpoint := [⟨279, true, (62049/500000)⟩, ⟨267, true, (154511/1000000)⟩, ⟨578, true, (108563/1000000)⟩, ⟨128, true, (422891/1000000)⟩, ⟨125, true, (357013/1000000)⟩, ⟨28, true, (334293/1000000)⟩, ⟨167, true, (121569/1000000)⟩, ⟨127, true, (171013/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [21, 30, 36, 40, 38, 32, 2], ⟨567, true, (95193/1000000)⟩⟩]
def state25 : List Endpoint := [⟨567, true, (95193/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-279/1000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-279/1000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-154511/1000000),[])]
def factor4 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-95193/1000000),[])]
def factor5 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[5]),(-1,[3])]
def factor11 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation12
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation12
def factor12 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation13
def rel : Relation := Relation.quad (3,4,5,7) [6] false
end CoordinateRelation13
def factor13 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[2, 3]), (1,[4, 9]), (-1,[2, 9]), (-1,[8])]
namespace CoordinateRelation14
def rel : Relation := Relation.quad (3,4,5,9) [6, 7] false
end CoordinateRelation14
def factor14 : Polynomial := [((32/125),[]), (-1,[3, 4]), (1,[2, 3]), (1,[4, 13]), (-1,[2, 13]), (-1,[12])]
def factor15 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-334293/1000000),[])]
def factor16 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-62049/500000),[])]
def factor24 : Polynomial := [(1,[2]),(-1,[4])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
def factor32 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
namespace CoordinateRelation33
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation33
def factor33 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state25, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨234, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨267, true, (154511/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((154511/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (95193/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((95193/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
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
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation12.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation12.rel.index facts true).getD [] = (CoordinateRelation12.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation12.rel.terms) hs (by decide +kernel) hr
    unfold factor12
    norm_num [CoordinateRelation12.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,4,5,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation13.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation13.rel.index facts true).getD [] = (CoordinateRelation13.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation13.rel.terms) hs (by decide +kernel) hr
    unfold factor13
    norm_num [CoordinateRelation13.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,4,5,9) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation14.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation14.rel.index facts true).getD [] = (CoordinateRelation14.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation14.rel.terms) hs (by decide +kernel) hr
    unfold factor14
    norm_num [CoordinateRelation14.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨28, true, (334293/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((334293/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (62049/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((62049/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation33.terms (by simpa [CoordinateRelation33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation33.terms) hs (by decide +kernel) hr
    unfold factor33
    norm_num [CoordinateRelation33.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((136351/1000000),(575529/1000000)), ((12571/100000),(470027/1000000)), ((529671/1000000),(876373/1000000)), ((531077/1000000),(54757/62500)), ((26549/50000),(876373/1000000)), ((531077/1000000),(54757/62500)), ((88871/250000),(427251/500000)), ((12389/100000),(542863/1000000)), ((139113/500000),(670757/1000000)), ((124583/200000),(220/251)), ((655683/1000000),1), ((7743/62500),(55703/100000)), ((12571/100000),(418577/1000000)), ((703253/1000000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(558181/1000000)), ((441819/1000000),(220/251)), ((441819/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((303293/1000000),(220/251)), ((31/251),(309651/500000)), ((7419/50000),(47993/62500)), ((13/25),(220/251)), ((39161/62500),1), ((31/251),(558181/1000000)), ((31/251),(516207/1000000)), ((611627/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,false,(558181/1000000)⟩, ⟨0,2,true,(441819/1000000)⟩, ⟨1,3,true,(441819/1000000)⟩, ⟨1,11,false,(558181/1000000)⟩, ⟨2,10,true,(39161/62500)⟩, ⟨3,6,true,(303293/1000000)⟩, ⟨4,8,false,(47993/62500)⟩, ⟨5,9,true,(13/25)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmmp.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(470329/1000000)), ((441819/1000000),(220/251)), ((529671/1000000),(220/251)), ((441819/1000000),(220/251)), ((441819/1000000),(220/251)), ((88279/250000),(220/251)), ((31/251),(145783/250000)), ((151521/1000000),(744181/1000000)), ((13/25),(220/251)), ((39161/62500),1), ((31/251),(558181/1000000)), ((31/251),(516207/1000000)), ((611627/1000000),1)]
def cutGroup1 : List Cut := [⟨6,7,false,(145783/250000)⟩, ⟨7,6,true,(88279/250000)⟩, ⟨8,8,false,(744181/1000000)⟩, ⟨9,8,true,(151521/1000000)⟩, ⟨10,5,true,(441819/1000000)⟩, ⟨11,4,true,(441819/1000000)⟩, ⟨12,1,false,(470329/1000000)⟩, ⟨12,3,true,(529671/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((2117/15625),(31657/55000)), ((25101/200000),(470329/1000000)), ((221909/500000),(220/251)), ((529671/1000000),(220/251)), ((441819/1000000),(220/251)), ((441819/1000000),(220/251)), ((88279/250000),(220/251)), ((31/251),(145783/250000)), ((151521/1000000),(17649/25000)), ((13/25),(220/251)), ((653177/1000000),1), ((30959/250000),(558181/1000000)), ((25101/200000),(460441/1000000)), ((611627/1000000),1)]
def cutGroup2 : List Cut := [⟨12,10,true,(653177/1000000)⟩, ⟨13,8,false,(17649/25000)⟩, ⟨14,12,false,(460441/1000000)⟩, ⟨15,0,true,(2117/15625)⟩, ⟨16,1,true,(25101/200000)⟩, ⟨17,12,true,(25101/200000)⟩, ⟨18,11,true,(30959/250000)⟩, ⟨0,2,true,(221909/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((2117/15625),(31657/55000)), ((25101/200000),(470329/1000000)), ((221909/500000),(438219/500000)), ((529671/1000000),(220/251)), ((441819/1000000),(220/251)), ((441819/1000000),(219041/250000)), ((88279/250000),(438219/500000)), ((24769/200000),(145783/250000)), ((16243/100000),(17649/25000)), ((54813/100000),(220/251)), ((653177/1000000),1), ((30959/250000),(557453/1000000)), ((25101/200000),(460441/1000000)), ((627849/1000000),1)]
def cutGroup3 : List Cut := [⟨1,11,false,(557453/1000000)⟩, ⟨2,2,false,(438219/500000)⟩, ⟨19,5,false,(219041/250000)⟩, ⟨19,13,true,(627849/1000000)⟩, ⟨20,7,true,(24769/200000)⟩, ⟨21,6,false,(438219/500000)⟩, ⟨5,9,true,(54813/100000)⟩, ⟨22,8,true,(16243/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((2117/15625),(31657/55000)), ((25101/200000),(470329/1000000)), ((221909/500000),(27387/31250)), ((529671/1000000),(219041/250000)), ((441819/1000000),(438219/500000)), ((529671/1000000),(219041/250000)), ((88793/250000),(438219/500000)), ((24769/200000),(559303/1000000)), ((186601/1000000),(17649/25000)), ((54813/100000),(220/251)), ((653177/1000000),1), ((30959/250000),(557453/1000000)), ((25101/200000),(460441/1000000)), ((627849/1000000),1)]
def cutGroup4 : List Cut := [⟨6,7,false,(559303/1000000)⟩, ⟨7,6,true,(88793/250000)⟩, ⟨9,8,true,(4187/25000)⟩, ⟨23,8,true,(186601/1000000)⟩, ⟨10,3,false,(219041/250000)⟩, ⟨10,5,true,(529671/1000000)⟩, ⟨24,4,false,(438219/500000)⟩, ⟨25,2,false,(27387/31250)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((2117/15625),(575529/1000000)), ((31391/250000),(470057/1000000)), ((221909/500000),(27387/31250)), ((529671/1000000),(438073/500000)), ((529671/1000000),(27387/31250)), ((529671/1000000),(438073/500000)), ((88793/250000),(438219/500000)), ((24769/200000),(559303/1000000)), ((186601/1000000),(17649/25000)), ((54813/100000),(220/251)), ((653177/1000000),1), ((30959/250000),(557453/1000000)), ((31391/250000),(460441/1000000)), ((627849/1000000),1)]
def cutGroup5 : List Cut := [⟨26,4,false,(27387/31250)⟩, ⟨27,3,false,(438073/500000)⟩, ⟨28,5,false,(438073/500000)⟩, ⟨29,12,true,(31391/250000)⟩, ⟨30,1,true,(31391/250000)⟩, ⟨11,4,true,(529671/1000000)⟩, ⟨31,0,false,(575529/1000000)⟩, ⟨12,1,false,(470057/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((136351/1000000),(575529/1000000)), ((12571/100000),(470057/1000000)), ((221909/500000),(27387/31250)), ((26549/50000),(438073/500000)), ((529671/1000000),(27387/31250)), ((529671/1000000),(438073/500000)), ((88793/250000),(438219/500000)), ((24769/200000),(559303/1000000)), ((186601/1000000),(350229/500000)), ((54813/100000),(220/251)), ((655507/1000000),1), ((7743/62500),(557453/1000000)), ((12571/100000),(458883/1000000)), ((627849/1000000),1)]
def cutGroup6 : List Cut := [⟨12,3,true,(26549/50000)⟩, ⟨12,10,true,(655507/1000000)⟩, ⟨13,8,false,(350229/500000)⟩, ⟨14,12,false,(458883/1000000)⟩, ⟨15,0,true,(136351/1000000)⟩, ⟨16,1,true,(12571/100000)⟩, ⟨17,12,true,(12571/100000)⟩, ⟨18,11,true,(7743/62500)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((136351/1000000),(575529/1000000)), ((12571/100000),(470057/1000000)), ((8883/20000),(876373/1000000)), ((26549/50000),(438073/500000)), ((529671/1000000),(27387/31250)), ((529671/1000000),(54757/62500)), ((88793/250000),(427251/500000)), ((12389/100000),(559303/1000000)), ((186601/1000000),(350229/500000)), ((54813/100000),(220/251)), ((655507/1000000),1), ((7743/62500),(55703/100000)), ((12571/100000),(458883/1000000)), ((703253/1000000),1)]
def cutGroup7 : List Cut := [⟨0,2,true,(8883/20000)⟩, ⟨1,11,false,(55703/100000)⟩, ⟨2,2,false,(876373/1000000)⟩, ⟨19,5,false,(54757/62500)⟩, ⟨19,13,true,(703253/1000000)⟩, ⟨20,7,true,(12389/100000)⟩, ⟨21,6,false,(876373/1000000)⟩, ⟨32,6,false,(427251/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((136351/1000000),(575529/1000000)), ((12571/100000),(470057/1000000)), ((529671/1000000),(876373/1000000)), ((26549/50000),(54757/62500)), ((529671/1000000),(876373/1000000)), ((26549/50000),(54757/62500)), ((88871/250000),(427251/500000)), ((12389/100000),(542863/1000000)), ((139113/500000),(350229/500000)), ((124583/200000),(220/251)), ((655507/1000000),1), ((7743/62500),(55703/100000)), ((12571/100000),(458883/1000000)), ((703253/1000000),1)]
def cutGroup8 : List Cut := [⟨5,9,true,(124583/200000)⟩, ⟨22,8,true,(139113/500000)⟩, ⟨6,7,false,(542863/1000000)⟩, ⟨7,6,true,(88871/250000)⟩, ⟨10,3,false,(54757/62500)⟩, ⟨10,5,true,(26549/50000)⟩, ⟨24,2,true,(529671/1000000)⟩, ⟨24,4,false,(876373/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨11,4,true,(26549/50000)⟩, ⟨12,1,false,(470027/1000000)⟩, ⟨12,3,true,(531077/1000000)⟩, ⟨12,10,true,(655683/1000000)⟩, ⟨13,8,false,(670757/1000000)⟩, ⟨14,12,false,(418577/1000000)⟩, ⟨33,5,true,(531077/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state25, e.Holds (areaVars W)) :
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
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRpmmmp.Stage0.terminalBox.Holds (coords a h b c e f X))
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
  have hkept4 := retain_endpoints hstate3 retainChecked4
  have hstate4 := replayWithCorners_sound hs hx hr hkept4 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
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
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  exact coordinate_bounds p hbox hs hstate25


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,9,7) false, Bracket.fact (7,8,1) false, Bracket.fact (5,6,2) false, Bracket.fact (7,2,9) false, Bracket.fact (3,7,5) false, Bracket.fact (6,2,9) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (6,0,4) false, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-4630653039/25000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-3921002143/125000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-9054274353/250000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-33543069043/500000000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((21060425893/500000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-124747710993/1000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-191763767/50000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-3686720427/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb16 := (Bracket.fact (3,7,5) false) :: (Bracket.fact (6,2,9) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (6,0,4) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central false, .hull 4, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨6, .central false, .hull 3, .hull 4, false, false⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩]) ht8 (by rfl)
  let tb19 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,2,9) false) :: tb16
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht16 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (8,9,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 6) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,3,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (8,9,7) false
    exact h
  let tb20 := (Bracket.fact (8,9,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨589, false, (5554806429/8000000000)⟩, ⟨158, false, (825772445497/1000000000000)⟩, ⟨459, false, (194344543659/500000000000)⟩, ⟨145, false, (468923/1000000)⟩, ⟨378, false, (2772560889917/5020000000000)⟩, ⟨359, false, (750663/1000000)⟩, ⟨358, false, (29385426913/62500000000)⟩, ⟨135, false, (876373/1000000)⟩, ⟨349, false, (51515254977/62500000000)⟩, ⟨347, false, (1984577118023/3137500000000)⟩, ⟨345, false, (469633820207/1000000000000)⟩, ⟨129, false, (8854061767/20000000000)⟩, ⟨128, false, (41800010089/50000000000)⟩, ⟨127, false, (922170577511/1568750000000)⟩, ⟨258, false, (5150511939/6250000000)⟩, ⟨124, false, (54757/62500)⟩, ⟨245, false, (65906042421/100000000000)⟩, ⟨234, false, (41104053891/62500000000)⟩, ⟨45, false, (16351434713/25000000000)⟩, ⟨38, false, (565730616171/1000000000000)⟩, ⟨35, false, (876373/1000000)⟩, ⟨34, false, (838951825459/1000000000000)⟩, ⟨29, false, (9260234821/20000000000)⟩, ⟨28, false, (57320349071/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨135, true, (530366179793/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (531077/1000000)⟩, ⟨345, true, (123627/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (34093957579/100000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (531077/1000000)⟩, ⟨245, true, (5436512289/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (529849483459/1000000000000)⟩, ⟨34, true, (172712957573/500000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (49551176883/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (5554806429/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((5554806429/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (825772445497/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((825772445497/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (194344543659/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((194344543659/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (468923/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((468923/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (2772560889917/5020000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((2772560889917/5020000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (750663/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((750663/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (29385426913/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((29385426913/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (876373/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((876373/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (51515254977/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((51515254977/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (1984577118023/3137500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((1984577118023/3137500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (469633820207/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((469633820207/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (8854061767/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((8854061767/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (41800010089/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((41800010089/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (922170577511/1568750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((922170577511/1568750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (5150511939/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((5150511939/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (54757/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((54757/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (65906042421/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((65906042421/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41104053891/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41104053891/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (16351434713/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((16351434713/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (565730616171/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((565730616171/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (876373/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((876373/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (838951825459/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((838951825459/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (9260234821/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((9260234821/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (57320349071/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((57320349071/100000000000))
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
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (530366179793/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-530366179793/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (531077/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-531077/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (123627/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-123627/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (34093957579/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-34093957579/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (531077/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-531077/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (5436512289/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-5436512289/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529849483459/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529849483459/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (172712957573/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-172712957573/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (49551176883/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-49551176883/500000000000))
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
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,4,5⟩
def clause : Clause := [[(-1,[23, 345]), (1,[34, 235]), (-1,[35, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,0,2,5,8⟩
def clause : Clause := [[(-1,[24, 458]), (-1,[45, 248]), (1,[48, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,4,7,9⟩
def clause : Clause := [[(-1,[124, 179]), (1,[127, 149]), (-1,[129, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 3 4 5 1 7
def clause : Clause := [[(1,[145, 37]), (-1,[157, 34]), (-1,[147, 35]), (-1,[457, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(-1,[245, 68]), (-1,[458, 26]), (1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 3 4 5 1 7
def clause : Clause := [[(1,[145, 237]), (-1,[157, 234]), (-1,[147, 235]), (-1,[457, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 7 0 2 6 8
def clause : Clause := [[(1,[26, 378]), (-1,[268, 37]), (-1,[68, 237]), (-1,[28, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (-1,[357, 14]), (-1,[57, 134]), (1,[37, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.supportPent (9,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := earSupportTerms (8,4,5,0,2) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (1,[36, 347]), (-1,[37, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (-1,[14, 347]), (1,[47, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨1,0,2,5,9⟩
def clause : Clause := [[(-1,[12, 159]), (1,[15, 129]), (-1,[19, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 3 1 2 4 5 8
def clause : Clause := [[(-1,[245, 138]), (-1,[458, 123]), (1,[258, 134]), (-1,[248, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 4 1 0 3 7 8
def clause : Clause := [[(-1,[37, 148]), (-1,[378, 14]), (1,[78, 134]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 5 7 0 2 4 8
def clause : Clause := [[(1,[24, 578]), (-1,[248, 57]), (-1,[48, 257]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 7 9 2 5 1 8
def clause : Clause := [[(-1,[125, 789]), (1,[158, 279]), (-1,[128, 579]), (-1,[258, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨0,2,5,1,9⟩
def clause : Clause := [[(-1,[25, 19]), (-1,[12, 59]), (1,[29, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨3,2,4,6,7⟩
def clause : Clause := [[(-1,[234, 367]), (1,[236, 347]), (-1,[237, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨4,2,5,1,6⟩
def clause : Clause := [[(1,[245, 146]), (-1,[124, 456]), (-1,[246, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 4 6 2 3 5 1
def clause : Clause := [[(1,[235, 146]), (-1,[135, 246]), (-1,[125, 346]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 6 8 0 2 4 5
def clause : Clause := [[(1,[24, 568]), (-1,[245, 68]), (-1,[45, 268]), (-1,[25, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨8,0,2,5,6⟩
def clause : Clause := [[(1,[28, 568]), (-1,[58, 268]), (-1,[68, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 1 7 2 4 5 8
def clause : Clause := [[(1,[245, 178]), (-1,[458, 127]), (-1,[258, 147]), (-1,[248, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨1,2,7,8,9⟩
def clause : Clause := [[(1,[127, 189]), (-1,[128, 179]), (-1,[129, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C27.terms (by simpa [C27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C28.terms (by
      have h := p.upper_area.1
      norm_num [C28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 8 4 5 0 2 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,0,2) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    signed_clause hs C65.terms (by simpa [C65.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [76, 66, 53], ⟨25, true, (142551/500000)⟩⟩, ⟨.polynomial 1, [80, 58, 79, 62, 26], ⟨123, true, (1706/15625)⟩⟩, ⟨.polynomial 2, [80, 57, 77, 59, 14], ⟨24, true, (104137/500000)⟩⟩, ⟨.polynomial 3, [82, 53, 76, 64, 24], ⟨235, true, (189909/1000000)⟩⟩, ⟨.polynomial 4, [1, 40, 73, 59, 20], ⟨48, true, (73749/500000)⟩⟩, ⟨.polynomial 5, [62, 41, 60, 43, 21], ⟨148, true, (193049/1000000)⟩⟩, ⟨.polynomial 6, [79, 59, 72, 2, 30], ⟨357, true, (9701/100000)⟩⟩, ⟨.polynomial 7, [85, 41, 71, 64, 18], ⟨14, true, (131101/1000000)⟩⟩]
def state0 : List Endpoint := [⟨14, true, (131101/1000000)⟩, ⟨357, true, (9701/100000)⟩, ⟨148, true, (193049/1000000)⟩, ⟨48, true, (73749/500000)⟩, ⟨235, true, (189909/1000000)⟩, ⟨24, true, (104137/500000)⟩, ⟨123, true, (1706/15625)⟩, ⟨25, true, (142551/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [65, 40, 62, 43, 11], ⟨127, true, (10809/62500)⟩⟩, ⟨.polynomial 9, [66, 37, 61, 44, 22], ⟨149, true, (98733/1000000)⟩⟩, ⟨.polynomial 10, [59, 42, 55, 45, 13], ⟨137, true, (13157/62500)⟩⟩, ⟨.polynomial 11, [43, 85, 46, 84, 48, 83, 14], ⟨37, true, (96017/500000)⟩⟩, ⟨.polynomial 12, [70, 75, 48, 89, 67, 79, 26], ⟨46, true, (24917/200000)⟩⟩, ⟨.polynomial 13, [45, 74, 48, 9, 50, 11, 16], ⟨237, true, (114651/1000000)⟩⟩, ⟨.polynomial 14, [65, 2, 77, 0, 89, 57, 18], ⟨26, true, (98621/1000000)⟩⟩, ⟨.polynomial 15, [14, 50, 68, 7, 81, 72, 18], ⟨27, true, (187871/1000000)⟩⟩]
def state1 : List Endpoint := [⟨27, true, (187871/1000000)⟩, ⟨26, true, (98621/1000000)⟩, ⟨237, true, (114651/1000000)⟩, ⟨46, true, (24917/200000)⟩, ⟨37, true, (96017/500000)⟩, ⟨137, true, (13157/62500)⟩, ⟨149, true, (98733/1000000)⟩, ⟨127, true, (10809/62500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [89, 51, 9, 8, 82, 65, 19], ⟨37, true, (59383/250000)⟩⟩, ⟨.polynomial 17, [90, 52, 85, 64, 89, 54, 24], ⟨47, true, (95703/1000000)⟩⟩, ⟨.polynomial 18, [58, 49, 44, 63, 57, 50, 19], ⟨379, true, (122573/1000000)⟩⟩, ⟨.polynomial 19, [80, 51, 68, 72, 17, 56, 34], ⟨357, true, (4879/50000)⟩⟩, ⟨.polynomial 20, [77, 83, 12, 71, 98, 53, 45], ⟨168, true, (12723/125000)⟩⟩, ⟨.polynomial 21, [71, 84, 90, 63, 94, 54, 42], ⟨568, true, (103367/1000000)⟩⟩, ⟨.polynomial 22, [6, 88, 75], ⟨25, true, (373871/1000000)⟩⟩, ⟨.polynomial 23, [8, 86, 74], ⟨28, true, (284621/1000000)⟩⟩]
def state2 : List Endpoint := [⟨28, true, (284621/1000000)⟩, ⟨25, true, (373871/1000000)⟩, ⟨568, true, (103367/1000000)⟩, ⟨168, true, (12723/125000)⟩, ⟨357, true, (4879/50000)⟩, ⟨379, true, (122573/1000000)⟩, ⟨47, true, (95703/1000000)⟩, ⟨37, true, (59383/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [6, 90, 61], ⟨45, true, (281703/1000000)⟩⟩, ⟨.polynomial 25, [78, 16, 57], ⟨125, true, (11217/31250)⟩⟩, ⟨.polynomial 26, [56, 28], ⟨469, true, (172993/1000000)⟩⟩, ⟨.polynomial 27, [88], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 28, [66], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [53, 82, 95, 13, 24, 84, 65], ⟨478, true, (62707/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [53, 81, 93, 15, 5, 88, 66], ⟨456, true, (136753/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [51, 11, 97, 14, 50, 37], ⟨378, false, (95959/200000)⟩⟩]
def state3 : List Endpoint := [⟨378, false, (95959/200000)⟩, ⟨456, true, (136753/1000000)⟩, ⟨478, true, (62707/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨469, true, (172993/1000000)⟩, ⟨125, true, (11217/31250)⟩, ⟨45, true, (281703/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [51, 74, 95, 103, 14, 79, 2], ⟨467, true, (130719/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [52, 75, 96, 104, 95, 14, 59], ⟨679, true, (97861/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [52, 71, 100, 16, 98, 24, 65], ⟨179, true, (18763/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [53, 72, 101, 17, 98, 68, 13], ⟨678, true, (23629/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [53, 84, 92, 96, 13, 109, 11], ⟨56, true, (164913/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [54, 85, 93, 97, 90, 17, 74], ⟨567, true, (93647/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [47, 5, 81, 86, 110, 30, 103], ⟨16, true, (98601/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [48, 6, 82, 87, 11, 96, 30], ⟨126, true, (61879/250000)⟩⟩]
def state4 : List Endpoint := [⟨126, true, (61879/250000)⟩, ⟨16, true, (98601/1000000)⟩, ⟨567, true, (93647/1000000)⟩, ⟨56, true, (164913/500000)⟩, ⟨678, true, (23629/250000)⟩, ⟨179, true, (18763/200000)⟩, ⟨679, true, (97861/1000000)⟩, ⟨467, true, (130719/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨126, true, (61879/250000)⟩, ⟨16, true, (98601/1000000)⟩, ⟨567, true, (93647/1000000)⟩, ⟨56, true, (164913/500000)⟩, ⟨678, true, (23629/250000)⟩, ⟨179, true, (18763/200000)⟩, ⟨679, true, (97861/1000000)⟩, ⟨467, true, (130719/1000000)⟩, ⟨378, false, (95959/200000)⟩, ⟨456, true, (136753/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨469, true, (172993/1000000)⟩, ⟨125, true, (11217/31250)⟩, ⟨28, true, (284621/1000000)⟩, ⟨25, true, (373871/1000000)⟩, ⟨568, true, (103367/1000000)⟩, ⟨168, true, (12723/125000)⟩, ⟨37, true, (59383/250000)⟩, ⟨27, true, (187871/1000000)⟩, ⟨46, true, (24917/200000)⟩, ⟨137, true, (13157/62500)⟩, ⟨149, true, (98733/1000000)⟩, ⟨14, true, (131101/1000000)⟩, ⟨148, true, (193049/1000000)⟩, ⟨235, true, (189909/1000000)⟩, ⟨589, false, (5554806429/8000000000)⟩, ⟨158, false, (825772445497/1000000000000)⟩, ⟨459, false, (194344543659/500000000000)⟩, ⟨145, false, (468923/1000000)⟩, ⟨359, false, (750663/1000000)⟩, ⟨358, false, (29385426913/62500000000)⟩, ⟨349, false, (51515254977/62500000000)⟩, ⟨347, false, (1984577118023/3137500000000)⟩, ⟨345, false, (469633820207/1000000000000)⟩, ⟨129, false, (8854061767/20000000000)⟩, ⟨127, false, (922170577511/1568750000000)⟩, ⟨258, false, (5150511939/6250000000)⟩, ⟨124, false, (54757/62500)⟩, ⟨245, false, (65906042421/100000000000)⟩, ⟨234, false, (41104053891/62500000000)⟩, ⟨45, false, (16351434713/25000000000)⟩, ⟨38, false, (565730616171/1000000000000)⟩, ⟨35, false, (876373/1000000)⟩, ⟨29, false, (9260234821/20000000000)⟩, ⟨28, false, (57320349071/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨135, true, (530366179793/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (531077/1000000)⟩, ⟨345, true, (123627/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (531077/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨35, true, (529849483459/1000000000000)⟩, ⟨34, true, (172712957573/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 23, 24, 27, 29, 30, 32, 34, 36, 40, 41, 42, 43, 45, 46, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 69, 71, 72, 73, 75, 76, 77, 78, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 95, 96, 97, 99, 100, 101, 103, 104, 106, 108, 110, 113, 114, 118, 119] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [33, 7, 60, 64, 65, 21], ⟨136, true, (54517/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 5,9, true⟩, [33, 13, 59, 65, 31, 29], ⟨569, false, (156281/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [10, 6, 61, 62, 86, 21, 16], ⟨26, true, (148531/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [11, 7, 62, 63, 21, 83], ⟨36, true, (2503/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [33, 56, 58, 60, 24, 7, 5], ⟨67, true, (37403/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [34, 57, 59, 61, 80, 30, 16], ⟨237, true, (225247/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [35, 58, 60, 62, 78, 19], ⟨127, true, (35303/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [36, 59, 61, 63, 41, 17], ⟨347, false, (264077/500000)⟩⟩]
def state5 : List Endpoint := [⟨347, false, (264077/500000)⟩, ⟨127, true, (35303/200000)⟩, ⟨237, true, (225247/1000000)⟩, ⟨67, true, (37403/250000)⟩, ⟨36, true, (2503/25000)⟩, ⟨26, true, (148531/1000000)⟩, ⟨569, false, (156281/250000)⟩, ⟨136, true, (54517/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [37, 60, 62, 64, 61, 24, 25], ⟨678, true, (48399/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [7, 15, 59, 11, 88, 10, 86], ⟨17, true, (93833/1000000)⟩⟩, ⟨.polynomial 29, [80, 55], ⟨48, true, (24067/125000)⟩⟩, ⟨.polynomial 30, [8, 87, 78], ⟨28, true, (334531/1000000)⟩⟩, ⟨.polynomial 31, [8, 88, 71], ⟨38, true, (7153/25000)⟩⟩, ⟨.polynomial 32, [91, 8, 15], ⟨56, true, (336259/1000000)⟩⟩, ⟨.polynomial 33, [83, 7, 66], ⟨125, true, (72503/200000)⟩⟩, ⟨.polynomial 34, [15, 82, 32], ⟨128, true, (4423/10000)⟩⟩]
def state6 : List Endpoint := [⟨128, true, (4423/10000)⟩, ⟨125, true, (72503/200000)⟩, ⟨56, true, (336259/1000000)⟩, ⟨38, true, (7153/25000)⟩, ⟨28, true, (334531/1000000)⟩, ⟨48, true, (24067/125000)⟩, ⟨17, true, (93833/1000000)⟩, ⟨678, true, (48399/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 35, [80, 76, 23], ⟨347, true, (316719/1000000)⟩⟩, ⟨.polynomial 36, [16, 76, 34], ⟨138, true, (151909/500000)⟩⟩, ⟨.polynomial 37, [78, 77, 9], ⟨378, true, (141399/500000)⟩⟩, ⟨.polynomial 38, [101, 79, 37, 83, 11], ⟨36, true, (2053/20000)⟩⟩, ⟨.polynomial 39, [95, 82, 31, 86, 30], ⟨235, true, (25307/100000)⟩⟩, ⟨.polynomial 40, [86, 81, 85, 42, 13], ⟨136, true, (65291/500000)⟩⟩, ⟨.polynomial 41, [104, 76, 45, 5, 32], ⟨47, true, (20429/200000)⟩⟩, ⟨.polynomial 42, [98, 80, 95, 89, 33], ⟨245, true, (12439/62500)⟩⟩]
def state7 : List Endpoint := [⟨245, true, (12439/62500)⟩, ⟨47, true, (20429/200000)⟩, ⟨136, true, (65291/500000)⟩, ⟨235, true, (25307/100000)⟩, ⟨36, true, (2053/20000)⟩, ⟨378, true, (141399/500000)⟩, ⟨138, true, (151909/500000)⟩, ⟨347, true, (316719/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 6, [105, 93, 102, 3, 70], ⟨357, true, (105523/1000000)⟩⟩, ⟨.polynomial 43, [108, 90, 48, 36, 63], ⟨13, true, (98123/1000000)⟩⟩, ⟨.polynomial 7, [109, 48, 103, 98, 61], ⟨14, true, (66153/500000)⟩⟩, ⟨.polynomial 44, [110, 78, 104, 12, 62], ⟨15, true, (95691/1000000)⟩⟩, ⟨.polynomial 45, [111, 77, 105, 12, 63], ⟨18, true, (28113/250000)⟩⟩, ⟨.polynomial 8, [101, 81, 14, 83, 58], ⟨127, true, (177223/1000000)⟩⟩, ⟨.polynomial 9, [102, 35, 98, 84, 66], ⟨149, true, (99469/1000000)⟩⟩, ⟨.polynomial 12, [7, 107, 86, 28, 101, 17, 68], ⟨46, true, (30613/200000)⟩⟩]
def state8 : List Endpoint := [⟨46, true, (30613/200000)⟩, ⟨149, true, (99469/1000000)⟩, ⟨127, true, (177223/1000000)⟩, ⟨18, true, (28113/250000)⟩, ⟨15, true, (95691/1000000)⟩, ⟨14, true, (66153/500000)⟩, ⟨13, true, (98123/1000000)⟩, ⟨357, true, (105523/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨46, true, (30613/200000)⟩, ⟨149, true, (99469/1000000)⟩, ⟨127, true, (177223/1000000)⟩, ⟨18, true, (28113/250000)⟩, ⟨15, true, (95691/1000000)⟩, ⟨14, true, (66153/500000)⟩, ⟨13, true, (98123/1000000)⟩, ⟨357, true, (105523/1000000)⟩, ⟨245, true, (12439/62500)⟩, ⟨47, true, (20429/200000)⟩, ⟨136, true, (65291/500000)⟩, ⟨235, true, (25307/100000)⟩, ⟨36, true, (2053/20000)⟩, ⟨378, true, (141399/500000)⟩, ⟨138, true, (151909/500000)⟩, ⟨347, true, (316719/1000000)⟩, ⟨128, true, (4423/10000)⟩, ⟨125, true, (72503/200000)⟩, ⟨38, true, (7153/25000)⟩, ⟨28, true, (334531/1000000)⟩, ⟨48, true, (24067/125000)⟩, ⟨17, true, (93833/1000000)⟩, ⟨347, false, (264077/500000)⟩, ⟨237, true, (225247/1000000)⟩, ⟨179, true, (18763/200000)⟩, ⟨378, false, (95959/200000)⟩, ⟨456, true, (136753/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨25, true, (373871/1000000)⟩, ⟨37, true, (59383/250000)⟩, ⟨148, true, (193049/1000000)⟩, ⟨589, false, (5554806429/8000000000)⟩, ⟨158, false, (825772445497/1000000000000)⟩, ⟨145, false, (468923/1000000)⟩, ⟨358, false, (29385426913/62500000000)⟩, ⟨129, false, (8854061767/20000000000)⟩, ⟨127, false, (922170577511/1568750000000)⟩, ⟨258, false, (5150511939/6250000000)⟩, ⟨124, false, (54757/62500)⟩, ⟨245, false, (65906042421/100000000000)⟩, ⟨234, false, (41104053891/62500000000)⟩, ⟨45, false, (16351434713/25000000000)⟩, ⟨38, false, (565730616171/1000000000000)⟩, ⟨35, false, (876373/1000000)⟩, ⟨29, false, (9260234821/20000000000)⟩, ⟨28, false, (57320349071/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨135, true, (530366179793/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (531077/1000000)⟩, ⟨345, true, (123627/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (531077/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529849483459/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 26, 37, 40, 41, 42, 43, 47, 50, 56, 58, 59, 61, 63, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 113, 115, 116] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [8, 10, 26, 28, 71, 62, 27], ⟨256, true, (78687/500000)⟩⟩, ⟨.polynomial 47, [9, 15, 57, 29, 71, 63, 28], ⟨258, true, (81271/250000)⟩⟩, ⟨.polynomial 14, [69, 32, 78, 25, 21, 62, 27], ⟨26, true, (9659/62500)⟩⟩, ⟨.polynomial 15, [32, 58, 72, 8, 81, 75, 37], ⟨27, true, (41143/200000)⟩⟩, ⟨.polynomial 16, [83, 59, 11, 9, 82, 69, 38], ⟨37, true, (240183/1000000)⟩⟩, ⟨.polynomial 48, [0, 36, 18, 10, 23, 60, 32], ⟨78, true, (153109/1000000)⟩⟩, ⟨.polynomial 49, [76, 84, 26, 75, 25, 63, 54], ⟨578, true, (108643/1000000)⟩⟩, ⟨.polynomial 19, [82, 60, 72, 76, 35, 64, 46], ⟨357, true, (57803/500000)⟩⟩]
def state9 : List Endpoint := [⟨357, true, (57803/500000)⟩, ⟨578, true, (108643/1000000)⟩, ⟨78, true, (153109/1000000)⟩, ⟨37, true, (240183/1000000)⟩, ⟨27, true, (41143/200000)⟩, ⟨26, true, (9659/62500)⟩, ⟨258, true, (81271/250000)⟩, ⟨256, true, (78687/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 20, [80, 84, 13, 75, 88, 62, 56], ⟨168, true, (101947/1000000)⟩⟩, ⟨.polynomial 50, [75, 0, 67, 68, 71, 63, 36], ⟨568, true, (60939/500000)⟩⟩, ⟨.polynomial 51, [27, 59, 26, 61, 8, 34, 43], ⟨279, true, (31893/250000)⟩⟩, ⟨.polynomial 22, [7, 89, 80], ⟨25, true, (78343/200000)⟩⟩, ⟨.polynomial 23, [9, 88, 79], ⟨28, true, (5321/15625)⟩⟩, ⟨.polynomial 52, [25, 13, 77], ⟨34, true, (69743/200000)⟩⟩, ⟨.polynomial 24, [23, 92, 71], ⟨45, true, (57629/200000)⟩⟩, ⟨.polynomial 53, [93, 9, 8], ⟨58, true, (5543/15625)⟩⟩]
def state10 : List Endpoint := [⟨58, true, (5543/15625)⟩, ⟨45, true, (57629/200000)⟩, ⟨34, true, (69743/200000)⟩, ⟨28, true, (5321/15625)⟩, ⟨25, true, (78343/200000)⟩, ⟨279, true, (31893/250000)⟩, ⟨568, true, (60939/500000)⟩, ⟨168, true, (101947/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 25, [85, 18, 69], ⟨125, true, (363223/1000000)⟩⟩, ⟨.polynomial 54, [16, 84, 7], ⟨258, true, (93063/250000)⟩⟩, ⟨.polynomial 55, [87, 7, 69], ⟨259, true, (78393/250000)⟩⟩, ⟨.polynomial 56, [0, 66], ⟨59, true, (102071/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [67, 89, 98, 16, 40, 90, 76], ⟨478, true, (26297/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [67, 88, 97, 18, 6, 29, 77], ⟨456, true, (141863/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [66, 14, 100, 17, 65, 57], ⟨378, false, (239753/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [66, 82, 99, 35, 32, 38, 2], ⟨467, true, (71371/500000)⟩⟩]
def state11 : List Endpoint := [⟨467, true, (71371/500000)⟩, ⟨378, false, (239753/500000)⟩, ⟨456, true, (141863/1000000)⟩, ⟨478, true, (26297/200000)⟩, ⟨59, true, (102071/1000000)⟩, ⟨259, true, (78393/250000)⟩, ⟨258, true, (93063/250000)⟩, ⟨125, true, (363223/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [66, 81, 102, 33, 101, 25, 76], ⟨179, true, (93919/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [67, 82, 103, 34, 101, 79, 15], ⟨678, true, (97509/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [67, 90, 97, 100, 14, 105, 11], ⟨56, true, (33697/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [68, 91, 98, 101, 96, 19, 84], ⟨567, true, (24049/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [50, 4, 88, 92, 14, 23], ⟨36, true, (6481/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [51, 5, 89, 93, 35, 34, 50], ⟨16, true, (50883/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [52, 6, 90, 94, 58, 102, 32], ⟨126, true, (133519/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [53, 7, 91, 95, 58, 86], ⟨146, false, (45071/100000)⟩⟩]
def state12 : List Endpoint := [⟨146, false, (45071/100000)⟩, ⟨126, true, (133519/500000)⟩, ⟨16, true, (50883/500000)⟩, ⟨36, true, (6481/62500)⟩, ⟨567, true, (24049/250000)⟩, ⟨56, true, (33697/100000)⟩, ⟨678, true, (97509/1000000)⟩, ⟨179, true, (93919/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [9, 6, 91, 92, 113, 28, 19], ⟨26, true, (20359/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [67, 86, 88, 90, 33, 6, 3], ⟨67, true, (158587/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [68, 87, 89, 91, 54, 18, 37], ⟨78, true, (176389/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [69, 88, 90, 92, 110, 46, 63], ⟨237, true, (52671/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [70, 89, 91, 93, 108, 19], ⟨127, true, (177363/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [71, 90, 92, 94, 91, 27, 28], ⟨678, true, (100501/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [70, 87, 89, 31, 42, 41, 115], ⟨17, true, (19193/200000)⟩⟩, ⟨.polynomial 30, [6, 115, 106], ⟨28, true, (43609/125000)⟩⟩]
def state13 : List Endpoint := [⟨28, true, (43609/125000)⟩, ⟨17, true, (19193/200000)⟩, ⟨678, true, (100501/1000000)⟩, ⟨127, true, (177363/1000000)⟩, ⟨237, true, (52671/200000)⟩, ⟨78, true, (176389/1000000)⟩, ⟨67, true, (158587/1000000)⟩, ⟨26, true, (20359/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨28, true, (43609/125000)⟩, ⟨17, true, (19193/200000)⟩, ⟨678, true, (100501/1000000)⟩, ⟨127, true, (177363/1000000)⟩, ⟨237, true, (52671/200000)⟩, ⟨78, true, (176389/1000000)⟩, ⟨67, true, (158587/1000000)⟩, ⟨26, true, (20359/125000)⟩, ⟨146, false, (45071/100000)⟩, ⟨126, true, (133519/500000)⟩, ⟨36, true, (6481/62500)⟩, ⟨567, true, (24049/250000)⟩, ⟨179, true, (93919/1000000)⟩, ⟨467, true, (71371/500000)⟩, ⟨378, false, (239753/500000)⟩, ⟨456, true, (141863/1000000)⟩, ⟨478, true, (26297/200000)⟩, ⟨59, true, (102071/1000000)⟩, ⟨258, true, (93063/250000)⟩, ⟨45, true, (57629/200000)⟩, ⟨25, true, (78343/200000)⟩, ⟨168, true, (101947/1000000)⟩, ⟨357, true, (57803/500000)⟩, ⟨37, true, (240183/1000000)⟩, ⟨46, true, (30613/200000)⟩, ⟨149, true, (99469/1000000)⟩, ⟨14, true, (66153/500000)⟩, ⟨136, true, (65291/500000)⟩, ⟨48, true, (24067/125000)⟩, ⟨347, false, (264077/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨589, false, (5554806429/8000000000)⟩, ⟨158, false, (825772445497/1000000000000)⟩, ⟨145, false, (468923/1000000)⟩, ⟨358, false, (29385426913/62500000000)⟩, ⟨129, false, (8854061767/20000000000)⟩, ⟨127, false, (922170577511/1568750000000)⟩, ⟨258, false, (5150511939/6250000000)⟩, ⟨124, false, (54757/62500)⟩, ⟨245, false, (65906042421/100000000000)⟩, ⟨234, false, (41104053891/62500000000)⟩, ⟨45, false, (16351434713/25000000000)⟩, ⟨38, false, (565730616171/1000000000000)⟩, ⟨35, false, (876373/1000000)⟩, ⟨29, false, (9260234821/20000000000)⟩, ⟨28, false, (57320349071/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨135, true, (530366179793/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (531077/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (531077/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529849483459/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 15, 16, 17, 18, 19, 20, 22, 25, 28, 31, 32, 35, 40, 41, 45, 50, 60, 62, 67, 68, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 57, [10, 24, 64], ⟨34, true, (349761/1000000)⟩⟩, ⟨.polynomial 32, [77, 7, 12], ⟨56, true, (347783/1000000)⟩⟩, ⟨.polynomial 33, [70, 5, 55], ⟨125, true, (363363/1000000)⟩⟩, ⟨.polynomial 34, [12, 69, 24], ⟨128, true, (92397/200000)⟩⟩, ⟨.polynomial 35, [68, 64, 17], ⟨347, true, (164371/500000)⟩⟩, ⟨.polynomial 58, [25, 80, 83, 22, 50], ⟨15, true, (99181/1000000)⟩⟩, ⟨.polynomial 38, [5, 66, 29, 70, 35], ⟨36, true, (2597/25000)⟩⟩, ⟨.polynomial 59, [80, 67, 11, 71, 36], ⟨236, true, (191/2000)⟩⟩]
def state14 : List Endpoint := [⟨236, true, (191/2000)⟩, ⟨36, true, (2597/25000)⟩, ⟨15, true, (99181/1000000)⟩, ⟨347, true, (164371/500000)⟩, ⟨128, true, (92397/200000)⟩, ⟨125, true, (363363/1000000)⟩, ⟨56, true, (347783/1000000)⟩, ⟨34, true, (349761/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 41, [7, 63, 34, 3, 38], ⟨47, true, (659/6250)⟩⟩, ⟨.polynomial 60, [80, 24, 79, 67, 17], ⟨245, true, (28091/125000)⟩⟩, ⟨.polynomial 7, [88, 35, 85, 81, 46], ⟨14, true, (6623/50000)⟩⟩, ⟨.polynomial 45, [89, 61, 86, 7, 47], ⟨18, true, (116587/1000000)⟩⟩, ⟨.polynomial 8, [83, 65, 9, 67, 46], ⟨127, true, (177391/1000000)⟩⟩, ⟨.polynomial 9, [84, 25, 80, 68, 50], ⟨149, true, (99563/1000000)⟩⟩, ⟨.polynomial 12, [4, 88, 70, 21, 83, 12, 52], ⟨46, true, (80743/500000)⟩⟩, ⟨.polynomial 46, [5, 42, 30, 46, 85, 77, 45], ⟨256, true, (164007/1000000)⟩⟩]
def state15 : List Endpoint := [⟨256, true, (164007/1000000)⟩, ⟨46, true, (80743/500000)⟩, ⟨149, true, (99563/1000000)⟩, ⟨127, true, (177391/1000000)⟩, ⟨18, true, (116587/1000000)⟩, ⟨14, true, (6623/50000)⟩, ⟨245, true, (28091/125000)⟩, ⟨47, true, (659/6250)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 14, [82, 39, 90, 20, 16, 76, 30], ⟨26, true, (41331/250000)⟩⟩, ⟨.polynomial 15, [37, 72, 85, 6, 93, 88, 51], ⟨27, true, (52321/250000)⟩⟩, ⟨.polynomial 16, [95, 73, 40, 7, 94, 83, 52], ⟨37, true, (121533/500000)⟩⟩, ⟨.polynomial 61, [81, 89, 16, 83, 50, 34, 27], ⟨235, true, (272229/1000000)⟩⟩, ⟨.polynomial 49, [89, 96, 48, 88, 20, 77, 68], ⟨578, true, (6911/62500)⟩⟩, ⟨.polynomial 62, [11, 95, 40, 87, 41, 75, 69], ⟨568, true, (60961/500000)⟩⟩, ⟨.polynomial 20, [93, 96, 11, 88, 100, 76, 70], ⟨168, true, (6373/62500)⟩⟩, ⟨.polynomial 51, [20, 72, 19, 74, 41, 35, 56], ⟨279, true, (13529/100000)⟩⟩]
def state16 : List Endpoint := [⟨279, true, (13529/100000)⟩, ⟨168, true, (6373/62500)⟩, ⟨568, true, (60961/500000)⟩, ⟨578, true, (6911/62500)⟩, ⟨235, true, (272229/1000000)⟩, ⟨37, true, (121533/500000)⟩, ⟨27, true, (52321/250000)⟩, ⟨26, true, (41331/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 22, [6, 100, 92], ⟨25, true, (98821/250000)⟩⟩, ⟨.polynomial 23, [8, 99, 91], ⟨28, true, (87831/250000)⟩⟩, ⟨.polynomial 52, [19, 11, 90], ⟨34, true, (179183/500000)⟩⟩, ⟨.polynomial 24, [18, 103, 84], ⟨45, true, (3643/12500)⟩⟩, ⟨.polynomial 53, [104, 33, 7], ⟨58, true, (75993/200000)⟩⟩, ⟨.polynomial 63, [21, 99, 93], ⟨234, true, (563/2000)⟩⟩, ⟨.polynomial 25, [98, 17, 83], ⟨125, true, (363391/1000000)⟩⟩, ⟨.polynomial 54, [15, 97, 9], ⟨258, true, (378929/1000000)⟩⟩]
def state17 : List Endpoint := [⟨258, true, (378929/1000000)⟩, ⟨125, true, (363391/1000000)⟩, ⟨234, true, (563/2000)⟩, ⟨58, true, (75993/200000)⟩, ⟨45, true, (3643/12500)⟩, ⟨34, true, (179183/500000)⟩, ⟨28, true, (87831/250000)⟩, ⟨25, true, (98821/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 55, [100, 8, 83], ⟨259, true, (32129/100000)⟩⟩, ⟨.polynomial 64, [42, 99, 10], ⟨128, true, (231003/500000)⟩⟩, ⟨.polynomial 56, [1, 81], ⟨59, true, (13073/125000)⟩⟩, ⟨.polynomial 27, [5], ⟨123, true, (563/2000)⟩⟩, ⟨.polynomial 65, [30], ⟨13, true, (99181/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [83, 103, 111, 20, 9, 27, 93], ⟨456, true, (18321/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [84, 104, 112, 21, 9, 6], ⟨568, true, (123127/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [83, 61, 115, 20, 82, 74], ⟨378, false, (479191/1000000)⟩⟩]
def state18 : List Endpoint := [⟨378, false, (479191/1000000)⟩, ⟨568, true, (123127/1000000)⟩, ⟨456, true, (18321/125000)⟩, ⟨13, true, (99181/1000000)⟩, ⟨123, true, (563/2000)⟩, ⟨59, true, (13073/125000)⟩, ⟨128, true, (231003/500000)⟩, ⟨259, true, (32129/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨378, false, (479191/1000000)⟩, ⟨568, true, (123127/1000000)⟩, ⟨456, true, (18321/125000)⟩, ⟨13, true, (99181/1000000)⟩, ⟨123, true, (563/2000)⟩, ⟨59, true, (13073/125000)⟩, ⟨128, true, (231003/500000)⟩, ⟨125, true, (363391/1000000)⟩, ⟨234, true, (563/2000)⟩, ⟨58, true, (75993/200000)⟩, ⟨34, true, (179183/500000)⟩, ⟨28, true, (87831/250000)⟩, ⟨25, true, (98821/250000)⟩, ⟨168, true, (6373/62500)⟩, ⟨578, true, (6911/62500)⟩, ⟨235, true, (272229/1000000)⟩, ⟨37, true, (121533/500000)⟩, ⟨27, true, (52321/250000)⟩, ⟨256, true, (164007/1000000)⟩, ⟨46, true, (80743/500000)⟩, ⟨149, true, (99563/1000000)⟩, ⟨127, true, (177391/1000000)⟩, ⟨18, true, (116587/1000000)⟩, ⟨14, true, (6623/50000)⟩, ⟨47, true, (659/6250)⟩, ⟨36, true, (2597/25000)⟩, ⟨15, true, (99181/1000000)⟩, ⟨347, true, (164371/500000)⟩, ⟨56, true, (347783/1000000)⟩, ⟨17, true, (19193/200000)⟩, ⟨678, true, (100501/1000000)⟩, ⟨237, true, (52671/200000)⟩, ⟨146, false, (45071/100000)⟩, ⟨567, true, (24049/250000)⟩, ⟨478, true, (26297/200000)⟩, ⟨357, true, (57803/500000)⟩, ⟨136, true, (65291/500000)⟩, ⟨48, true, (24067/125000)⟩, ⟨347, false, (264077/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (5554806429/8000000000)⟩, ⟨158, false, (825772445497/1000000000000)⟩, ⟨145, false, (468923/1000000)⟩, ⟨358, false, (29385426913/62500000000)⟩, ⟨129, false, (8854061767/20000000000)⟩, ⟨127, false, (922170577511/1568750000000)⟩, ⟨258, false, (5150511939/6250000000)⟩, ⟨124, false, (54757/62500)⟩, ⟨245, false, (65906042421/100000000000)⟩, ⟨234, false, (41104053891/62500000000)⟩, ⟨45, false, (16351434713/25000000000)⟩, ⟨38, false, (565730616171/1000000000000)⟩, ⟨35, false, (876373/1000000)⟩, ⟨29, false, (9260234821/20000000000)⟩, ⟨28, false, (57320349071/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨135, true, (530366179793/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (531077/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (531077/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529849483459/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 13, 14, 15, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 31, 33, 34, 35, 38, 41, 42, 44, 48, 51, 56, 62, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [51, 67, 81, 25, 24, 27, 34], ⟨467, true, (14693/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [51, 66, 84, 25, 83, 21, 61], ⟨179, true, (93933/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [40, 1, 70, 74, 12, 18], ⟨36, true, (105903/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [41, 2, 71, 75, 6, 26, 32], ⟨16, true, (20657/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [42, 3, 72, 76, 12, 35], ⟨236, true, (4797/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [43, 4, 73, 77, 9, 84, 26], ⟨126, true, (33579/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [6, 36, 73, 74, 92, 23, 17], ⟨26, true, (82851/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [49, 68, 70, 72, 26, 35, 3], ⟨67, true, (81659/500000)⟩⟩]
def state19 : List Endpoint := [⟨67, true, (81659/500000)⟩, ⟨26, true, (82851/500000)⟩, ⟨126, true, (33579/125000)⟩, ⟨236, true, (4797/50000)⟩, ⟨16, true, (20657/200000)⟩, ⟨36, true, (105903/1000000)⟩, ⟨179, true, (93933/1000000)⟩, ⟨467, true, (14693/100000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [50, 69, 71, 73, 45, 17, 30], ⟨78, true, (45971/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [51, 70, 72, 74, 17, 24, 13], ⟨237, true, (137953/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [50, 67, 69, 24, 36, 32, 92], ⟨17, true, (96987/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [51, 68, 70, 25, 18, 17, 86], ⟨127, true, (178639/1000000)⟩⟩, ⟨.polynomial 30, [5, 93, 86], ⟨28, true, (175851/500000)⟩⟩, ⟨.polynomial 57, [10, 32, 85], ⟨34, true, (360389/1000000)⟩⟩, ⟨.polynomial 32, [97, 6, 47], ⟨56, true, (176257/500000)⟩⟩, ⟨.polynomial 66, [98, 6, 29], ⟨58, true, (19373/50000)⟩⟩]
def state20 : List Endpoint := [⟨58, true, (19373/50000)⟩, ⟨56, true, (176257/500000)⟩, ⟨34, true, (360389/1000000)⟩, ⟨28, true, (175851/500000)⟩, ⟨127, true, (178639/1000000)⟩, ⟨17, true, (96987/1000000)⟩, ⟨237, true, (137953/500000)⟩, ⟨78, true, (45971/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 67, [11, 94, 88], ⟨234, true, (14097/50000)⟩⟩, ⟨.polynomial 33, [93, 5, 78], ⟨125, true, (364639/1000000)⟩⟩, ⟨.polynomial 68, [36, 92, 19], ⟨258, true, (190067/500000)⟩⟩, ⟨.polynomial 34, [13, 93, 32], ⟨128, true, (1159/2500)⟩⟩, ⟨.polynomial 35, [92, 88, 19], ⟨347, true, (33293/100000)⟩⟩, ⟨.polynomial 58, [33, 103, 106, 26, 74], ⟨15, true, (50201/500000)⟩⟩, ⟨.polynomial 38, [8, 90, 38, 94, 60], ⟨36, true, (106259/1000000)⟩⟩, ⟨.polynomial 59, [6, 91, 13, 95, 61], ⟨236, true, (24557/250000)⟩⟩]
def state21 : List Endpoint := [⟨236, true, (24557/250000)⟩, ⟨36, true, (106259/1000000)⟩, ⟨15, true, (50201/500000)⟩, ⟨347, true, (33293/100000)⟩, ⟨128, true, (1159/2500)⟩, ⟨258, true, (190067/500000)⟩, ⟨125, true, (364639/1000000)⟩, ⟨234, true, (14097/50000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨236, true, (24557/250000)⟩, ⟨36, true, (106259/1000000)⟩, ⟨15, true, (50201/500000)⟩, ⟨347, true, (33293/100000)⟩, ⟨128, true, (1159/2500)⟩, ⟨258, true, (190067/500000)⟩, ⟨125, true, (364639/1000000)⟩, ⟨234, true, (14097/50000)⟩, ⟨58, true, (19373/50000)⟩, ⟨56, true, (176257/500000)⟩, ⟨34, true, (360389/1000000)⟩, ⟨28, true, (175851/500000)⟩, ⟨127, true, (178639/1000000)⟩, ⟨17, true, (96987/1000000)⟩, ⟨237, true, (137953/500000)⟩, ⟨78, true, (45971/250000)⟩, ⟨26, true, (82851/500000)⟩, ⟨126, true, (33579/125000)⟩, ⟨179, true, (93933/1000000)⟩, ⟨378, false, (479191/1000000)⟩, ⟨456, true, (18321/125000)⟩, ⟨123, true, (563/2000)⟩, ⟨25, true, (98821/250000)⟩, ⟨37, true, (121533/500000)⟩, ⟨149, true, (99563/1000000)⟩, ⟨14, true, (6623/50000)⟩, ⟨146, false, (45071/100000)⟩, ⟨478, true, (26297/200000)⟩, ⟨357, true, (57803/500000)⟩, ⟨136, true, (65291/500000)⟩, ⟨48, true, (24067/125000)⟩, ⟨347, false, (264077/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (5554806429/8000000000)⟩, ⟨158, false, (825772445497/1000000000000)⟩, ⟨145, false, (468923/1000000)⟩, ⟨358, false, (29385426913/62500000000)⟩, ⟨129, false, (8854061767/20000000000)⟩, ⟨127, false, (922170577511/1568750000000)⟩, ⟨258, false, (5150511939/6250000000)⟩, ⟨124, false, (54757/62500)⟩, ⟨245, false, (65906042421/100000000000)⟩, ⟨234, false, (41104053891/62500000000)⟩, ⟨45, false, (16351434713/25000000000)⟩, ⟨38, false, (565730616171/1000000000000)⟩, ⟨35, false, (876373/1000000)⟩, ⟨29, false, (9260234821/20000000000)⟩, ⟨28, false, (57320349071/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨135, true, (530366179793/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (531077/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (531077/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529849483459/1000000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 22, 24, 26, 28, 36, 40, 44, 47, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 41, [10, 56, 25, 3, 32], ⟨47, true, (2153/20000)⟩⟩, ⟨.polynomial 60, [73, 21, 72, 60, 27], ⟨245, true, (3598/15625)⟩⟩, ⟨.polynomial 7, [80, 26, 77, 74, 39], ⟨14, true, (414/3125)⟩⟩, ⟨.polynomial 45, [81, 54, 78, 7, 40], ⟨18, true, (58463/500000)⟩⟩, ⟨.polynomial 9, [76, 22, 72, 60, 42], ⟨149, true, (12447/125000)⟩⟩, ⟨.polynomial 69, [13, 72, 79, 10, 52], ⟨568, true, (124539/1000000)⟩⟩, ⟨.polynomial 12, [4, 80, 63, 22, 76, 15, 45], ⟨46, true, (164033/1000000)⟩⟩, ⟨.polynomial 46, [5, 36, 27, 28, 78, 70, 39], ⟨256, true, (8367/50000)⟩⟩]
def state22 : List Endpoint := [⟨256, true, (8367/50000)⟩, ⟨46, true, (164033/1000000)⟩, ⟨568, true, (124539/1000000)⟩, ⟨149, true, (12447/125000)⟩, ⟨18, true, (58463/500000)⟩, ⟨14, true, (414/3125)⟩, ⟨245, true, (3598/15625)⟩, ⟨47, true, (2153/20000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 14, [75, 31, 82, 22, 19, 69, 27], ⟨26, true, (168977/1000000)⟩⟩, ⟨.polynomial 15, [31, 65, 78, 6, 85, 81, 44], ⟨27, true, (52499/250000)⟩⟩, ⟨.polynomial 16, [87, 66, 38, 7, 86, 76, 45], ⟨37, true, (243071/1000000)⟩⟩, ⟨.polynomial 61, [74, 82, 17, 76, 32, 31, 37], ⟨235, true, (138109/500000)⟩⟩, ⟨.polynomial 49, [82, 88, 42, 81, 23, 70, 61], ⟨578, true, (55479/500000)⟩⟩, ⟨.polynomial 19, [20, 67, 79, 82, 34, 71, 53], ⟨357, true, (116183/1000000)⟩⟩, ⟨.polynomial 70, [71, 26, 19, 70, 84, 68, 55], ⟨178, true, (59109/500000)⟩⟩, ⟨.polynomial 20, [87, 89, 12, 82, 93, 70, 64], ⟨168, true, (10197/100000)⟩⟩]
def state23 : List Endpoint := [⟨168, true, (10197/100000)⟩, ⟨178, true, (59109/500000)⟩, ⟨357, true, (116183/1000000)⟩, ⟨578, true, (55479/500000)⟩, ⟨235, true, (138109/500000)⟩, ⟨37, true, (243071/1000000)⟩, ⟨27, true, (52499/250000)⟩, ⟨26, true, (168977/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 51, [22, 66, 20, 68, 21, 34, 50], ⟨279, true, (68259/500000)⟩⟩, ⟨.polynomial 22, [7, 93, 86], ⟨25, true, (98999/250000)⟩⟩, ⟨.polynomial 23, [9, 92, 85], ⟨28, true, (354977/1000000)⟩⟩, ⟨.polynomial 52, [20, 12, 84], ⟨34, true, (90823/250000)⟩⟩, ⟨.polynomial 24, [19, 96, 78], ⟨45, true, (5873/20000)⟩⟩, ⟨.polynomial 53, [97, 36, 8], ⟨58, true, (193921/500000)⟩⟩, ⟨.polynomial 63, [22, 93, 87], ⟨234, true, (71057/250000)⟩⟩, ⟨.polynomial 54, [15, 90, 17], ⟨258, true, (384879/1000000)⟩⟩]
def state24 : List Endpoint := [⟨258, true, (384879/1000000)⟩, ⟨234, true, (71057/250000)⟩, ⟨58, true, (193921/500000)⟩, ⟨45, true, (5873/20000)⟩, ⟨34, true, (90823/250000)⟩, ⟨28, true, (354977/1000000)⟩, ⟨25, true, (98999/250000)⟩, ⟨279, true, (68259/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 55, [93, 7, 76], ⟨259, true, (161259/500000)⟩⟩, ⟨.polynomial 64, [42, 92, 9], ⟨128, true, (231801/500000)⟩⟩, ⟨.polynomial 56, [1, 74], ⟨59, true, (104983/1000000)⟩⟩, ⟨.polynomial 27, [4], ⟨123, true, (71057/250000)⟩⟩, ⟨.polynomial 65, [30], ⟨13, true, (50201/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [76, 96, 103, 20, 8, 27, 86], ⟨456, true, (73913/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [77, 97, 104, 21, 8, 6], ⟨568, true, (12537/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [75, 91, 105, 32, 30, 34, 58], ⟨467, true, (3729/25000)⟩⟩]
def state25 : List Endpoint := [⟨467, true, (3729/25000)⟩, ⟨568, true, (12537/100000)⟩, ⟨456, true, (73913/500000)⟩, ⟨13, true, (50201/500000)⟩, ⟨123, true, (71057/250000)⟩, ⟨59, true, (104983/1000000)⟩, ⟨128, true, (231801/500000)⟩, ⟨259, true, (161259/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [75, 90, 108, 31, 107, 27, 85], ⟨179, true, (18787/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [75, 98, 104, 33, 102, 19, 91], ⟨567, true, (48139/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [65, 2, 95, 99, 14, 23], ⟨36, true, (106771/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [66, 3, 96, 100, 6, 32, 48], ⟨16, true, (104201/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [67, 4, 97, 101, 13, 50], ⟨236, true, (98631/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [68, 5, 98, 102, 9, 109, 49], ⟨126, true, (135259/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [69, 6, 99, 103, 100, 33, 5], ⟨169, true, (47161/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [74, 93, 95, 97, 32, 48, 3], ⟨67, true, (82657/500000)⟩⟩]
def state26 : List Endpoint := [⟨67, true, (82657/500000)⟩, ⟨169, true, (47161/500000)⟩, ⟨126, true, (135259/500000)⟩, ⟨236, true, (98631/1000000)⟩, ⟨16, true, (104201/1000000)⟩, ⟨36, true, (106771/1000000)⟩, ⟨567, true, (48139/500000)⟩, ⟨179, true, (18787/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨67, true, (82657/500000)⟩, ⟨169, true, (47161/500000)⟩, ⟨126, true, (135259/500000)⟩, ⟨236, true, (98631/1000000)⟩, ⟨36, true, (106771/1000000)⟩, ⟨567, true, (48139/500000)⟩, ⟨179, true, (18787/200000)⟩, ⟨467, true, (3729/25000)⟩, ⟨568, true, (12537/100000)⟩, ⟨456, true, (73913/500000)⟩, ⟨123, true, (71057/250000)⟩, ⟨59, true, (104983/1000000)⟩, ⟨128, true, (231801/500000)⟩, ⟨234, true, (71057/250000)⟩, ⟨58, true, (193921/500000)⟩, ⟨28, true, (354977/1000000)⟩, ⟨25, true, (98999/250000)⟩, ⟨168, true, (10197/100000)⟩, ⟨178, true, (59109/500000)⟩, ⟨357, true, (116183/1000000)⟩, ⟨578, true, (55479/500000)⟩, ⟨235, true, (138109/500000)⟩, ⟨37, true, (243071/1000000)⟩, ⟨26, true, (168977/1000000)⟩, ⟨256, true, (8367/50000)⟩, ⟨46, true, (164033/1000000)⟩, ⟨149, true, (12447/125000)⟩, ⟨18, true, (58463/500000)⟩, ⟨14, true, (414/3125)⟩, ⟨15, true, (50201/500000)⟩, ⟨125, true, (364639/1000000)⟩, ⟨378, false, (479191/1000000)⟩, ⟨146, false, (45071/100000)⟩, ⟨478, true, (26297/200000)⟩, ⟨136, true, (65291/500000)⟩, ⟨48, true, (24067/125000)⟩, ⟨347, false, (264077/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (5554806429/8000000000)⟩, ⟨158, false, (825772445497/1000000000000)⟩, ⟨145, false, (468923/1000000)⟩, ⟨358, false, (29385426913/62500000000)⟩, ⟨129, false, (8854061767/20000000000)⟩, ⟨127, false, (922170577511/1568750000000)⟩, ⟨258, false, (5150511939/6250000000)⟩, ⟨124, false, (54757/62500)⟩, ⟨245, false, (65906042421/100000000000)⟩, ⟨234, false, (41104053891/62500000000)⟩, ⟨38, false, (565730616171/1000000000000)⟩, ⟨35, false, (876373/1000000)⟩, ⟨29, false, (9260234821/20000000000)⟩, ⟨28, false, (57320349071/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (530366179793/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (531077/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (531077/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529849483459/1000000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 17, 18, 21, 22, 24, 25, 26, 27, 28, 29, 31, 32, 33, 35, 36, 37, 42, 46, 59, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [40, 58, 60, 62, 35, 14, 27], ⟨78, true, (185651/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [41, 59, 61, 63, 14, 22, 11], ⟨237, true, (55879/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [40, 56, 58, 22, 31, 29, 80], ⟨17, true, (24299/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [41, 57, 59, 23, 33, 15, 74], ⟨127, true, (8951/50000)⟩⟩, ⟨.polynomial 57, [8, 29, 72], ⟨34, true, (90951/250000)⟩⟩, ⟨.polynomial 32, [84, 5, 10], ⟨56, true, (11081/31250)⟩⟩, ⟨.polynomial 66, [85, 5, 26], ⟨58, true, (389609/1000000)⟩⟩, ⟨.polynomial 67, [10, 81, 75], ⟨234, true, (284631/1000000)⟩⟩]
def state27 : List Endpoint := [⟨234, true, (284631/1000000)⟩, ⟨58, true, (389609/1000000)⟩, ⟨56, true, (11081/31250)⟩, ⟨34, true, (90951/250000)⟩, ⟨127, true, (8951/50000)⟩, ⟨17, true, (24299/250000)⟩, ⟨237, true, (55879/200000)⟩, ⟨78, true, (185651/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 33, [80, 4, 66], ⟨125, true, (18251/50000)⟩⟩, ⟨.polynomial 68, [33, 79, 17], ⟨258, true, (38571/100000)⟩⟩, ⟨.polynomial 34, [12, 80, 27], ⟨128, true, (29093/62500)⟩⟩, ⟨.polynomial 35, [79, 76, 18], ⟨347, true, (8379/25000)⟩⟩, ⟨.polynomial 58, [28, 90, 93, 23, 62], ⟨15, true, (50313/500000)⟩⟩, ⟨.polynomial 38, [8, 78, 35, 81, 49], ⟨36, true, (106861/1000000)⟩⟩, ⟨.polynomial 59, [6, 79, 12, 82, 50], ⟨236, true, (24829/250000)⟩⟩, ⟨.polynomial 41, [10, 75, 43, 3, 52], ⟨47, true, (10851/100000)⟩⟩]
def state28 : List Endpoint := [⟨47, true, (10851/100000)⟩, ⟨236, true, (24829/250000)⟩, ⟨36, true, (106861/1000000)⟩, ⟨15, true, (50313/500000)⟩, ⟨347, true, (8379/25000)⟩, ⟨128, true, (29093/62500)⟩, ⟨258, true, (38571/100000)⟩, ⟨125, true, (18251/50000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 60, [91, 25, 90, 79, 48], ⟨245, true, (115877/500000)⟩⟩, ⟨.polynomial 7, [98, 43, 95, 92, 59], ⟨14, true, (132483/1000000)⟩⟩, ⟨.polynomial 45, [99, 73, 96, 7, 60], ⟨18, true, (117323/1000000)⟩⟩, ⟨.polynomial 71, [8, 25, 90, 37, 62], ⟨189, true, (46543/500000)⟩⟩, ⟨.polynomial 69, [13, 90, 97, 10, 71], ⟨568, true, (3931/31250)⟩⟩, ⟨.polynomial 12, [4, 98, 82, 44, 94, 15, 65], ⟨46, true, (165273/1000000)⟩⟩, ⟨.polynomial 46, [5, 56, 31, 32, 96, 88, 59], ⟨256, true, (168659/1000000)⟩⟩, ⟨.polynomial 14, [93, 45, 100, 21, 38, 88, 54], ⟨26, true, (170291/1000000)⟩⟩]
def state29 : List Endpoint := [⟨26, true, (170291/1000000)⟩, ⟨256, true, (168659/1000000)⟩, ⟨46, true, (165273/1000000)⟩, ⟨568, true, (3931/31250)⟩, ⟨189, true, (46543/500000)⟩, ⟨18, true, (117323/1000000)⟩, ⟨14, true, (132483/1000000)⟩, ⟨245, true, (115877/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 15, [40, 84, 96, 6, 103, 99, 64], ⟨27, true, (105069/500000)⟩⟩, ⟨.polynomial 16, [105, 85, 44, 7, 104, 94, 65], ⟨37, true, (121617/500000)⟩⟩, ⟨.polynomial 61, [92, 100, 17, 94, 36, 35, 58], ⟨235, true, (277977/1000000)⟩⟩, ⟨.polynomial 49, [100, 106, 62, 99, 42, 89, 80], ⟨578, true, (111399/1000000)⟩⟩, ⟨.polynomial 19, [20, 86, 97, 100, 38, 90, 73], ⟨357, true, (116759/1000000)⟩⟩, ⟨.polynomial 70, [90, 25, 19, 89, 102, 87, 75], ⟨178, true, (59529/500000)⟩⟩, ⟨.polynomial 20, [105, 107, 12, 100, 111, 89, 83], ⟨168, true, (101971/1000000)⟩⟩, ⟨.polynomial 51, [22, 85, 20, 87, 21, 37, 70], ⟨279, true, (137409/1000000)⟩⟩]
def state30 : List Endpoint := [⟨279, true, (137409/1000000)⟩, ⟨168, true, (101971/1000000)⟩, ⟨178, true, (59529/500000)⟩, ⟨357, true, (116759/1000000)⟩, ⟨578, true, (111399/1000000)⟩, ⟨235, true, (277977/1000000)⟩, ⟨37, true, (121617/500000)⟩, ⟨27, true, (105069/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨279, true, (137409/1000000)⟩, ⟨168, true, (101971/1000000)⟩, ⟨178, true, (59529/500000)⟩, ⟨357, true, (116759/1000000)⟩, ⟨578, true, (111399/1000000)⟩, ⟨235, true, (277977/1000000)⟩, ⟨37, true, (121617/500000)⟩, ⟨27, true, (105069/500000)⟩, ⟨26, true, (170291/1000000)⟩, ⟨256, true, (168659/1000000)⟩, ⟨46, true, (165273/1000000)⟩, ⟨568, true, (3931/31250)⟩, ⟨189, true, (46543/500000)⟩, ⟨18, true, (117323/1000000)⟩, ⟨14, true, (132483/1000000)⟩, ⟨245, true, (115877/500000)⟩, ⟨47, true, (10851/100000)⟩, ⟨236, true, (24829/250000)⟩, ⟨36, true, (106861/1000000)⟩, ⟨15, true, (50313/500000)⟩, ⟨347, true, (8379/25000)⟩, ⟨125, true, (18251/50000)⟩, ⟨56, true, (11081/31250)⟩, ⟨127, true, (8951/50000)⟩, ⟨17, true, (24299/250000)⟩, ⟨237, true, (55879/200000)⟩, ⟨78, true, (185651/1000000)⟩, ⟨169, true, (47161/500000)⟩, ⟨126, true, (135259/500000)⟩, ⟨179, true, (18787/200000)⟩, ⟨146, false, (45071/100000)⟩, ⟨478, true, (26297/200000)⟩, ⟨136, true, (65291/500000)⟩, ⟨48, true, (24067/125000)⟩, ⟨347, false, (264077/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (5554806429/8000000000)⟩, ⟨158, false, (825772445497/1000000000000)⟩, ⟨145, false, (468923/1000000)⟩, ⟨358, false, (29385426913/62500000000)⟩, ⟨129, false, (8854061767/20000000000)⟩, ⟨127, false, (922170577511/1568750000000)⟩, ⟨258, false, (5150511939/6250000000)⟩, ⟨124, false, (54757/62500)⟩, ⟨245, false, (65906042421/100000000000)⟩, ⟨234, false, (41104053891/62500000000)⟩, ⟨38, false, (565730616171/1000000000000)⟩, ⟨35, false, (876373/1000000)⟩, ⟨29, false, (9260234821/20000000000)⟩, ⟨28, false, (57320349071/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (530366179793/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (531077/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (531077/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529849483459/1000000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 26, 28, 29, 30, 31, 33, 34, 38, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 22, [7, 76, 69], ⟨25, true, (198069/500000)⟩⟩, ⟨.polynomial 23, [9, 75, 68], ⟨28, true, (356291/1000000)⟩⟩, ⟨.polynomial 52, [20, 12, 67], ⟨34, true, (182567/500000)⟩⟩, ⟨.polynomial 24, [19, 79, 62], ⟨45, true, (29451/100000)⟩⟩, ⟨.polynomial 53, [80, 30, 8], ⟨58, true, (7801/20000)⟩⟩, ⟨.polynomial 63, [22, 76, 70], ⟨234, true, (71329/250000)⟩⟩, ⟨.polynomial 54, [15, 73, 17], ⟨258, true, (387451/1000000)⟩⟩, ⟨.polynomial 55, [76, 7, 60], ⟨259, true, (323409/1000000)⟩⟩]
def state31 : List Endpoint := [⟨259, true, (323409/1000000)⟩, ⟨258, true, (387451/1000000)⟩, ⟨234, true, (71329/250000)⟩, ⟨58, true, (7801/20000)⟩, ⟨45, true, (29451/100000)⟩, ⟨34, true, (182567/500000)⟩, ⟨28, true, (356291/1000000)⟩, ⟨25, true, (198069/500000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 64, [36, 75, 9], ⟨128, true, (465489/1000000)⟩⟩, ⟨.polynomial 56, [1, 59], ⟨59, true, (105273/1000000)⟩⟩, ⟨.polynomial 27, [4], ⟨123, true, (71329/250000)⟩⟩, ⟨.polynomial 65, [30], ⟨13, true, (50313/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [61, 79, 86, 20, 8, 27, 70], ⟨456, true, (74103/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [62, 80, 87, 21, 8, 6], ⟨568, true, (63073/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [61, 17, 90, 20, 60, 53], ⟨378, false, (479173/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [61, 76, 89, 33, 31, 35, 46], ⟨467, true, (37527/250000)⟩⟩]
def state32 : List Endpoint := [⟨467, true, (37527/250000)⟩, ⟨378, false, (479173/1000000)⟩, ⟨568, true, (63073/500000)⟩, ⟨456, true, (74103/500000)⟩, ⟨13, true, (50313/500000)⟩, ⟨123, true, (71329/250000)⟩, ⟨59, true, (105273/1000000)⟩, ⟨128, true, (465489/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [61, 81, 87, 33, 85, 19, 75], ⟨567, true, (96359/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [51, 1, 79, 82, 14, 23], ⟨36, true, (26781/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [52, 2, 80, 83, 6, 32, 42], ⟨16, true, (1631/15625)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [53, 3, 81, 84, 13, 44], ⟨236, true, (99437/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [54, 4, 82, 85, 9, 92, 43], ⟨126, true, (135611/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [59, 76, 78, 80, 31, 43, 2], ⟨67, true, (83041/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [60, 77, 79, 81, 55, 17, 35], ⟨78, true, (23291/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [61, 78, 80, 82, 17, 28, 12], ⟨237, true, (35111/125000)⟩⟩]
def state33 : List Endpoint := [⟨237, true, (35111/125000)⟩, ⟨78, true, (23291/125000)⟩, ⟨67, true, (83041/500000)⟩, ⟨126, true, (135611/500000)⟩, ⟨236, true, (99437/1000000)⟩, ⟨16, true, (1631/15625)⟩, ⟨36, true, (26781/250000)⟩, ⟨567, true, (96359/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [60, 76, 77, 28, 43, 37, 99], ⟨17, true, (97279/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [61, 77, 78, 29, 46, 16, 93], ⟨127, true, (44831/250000)⟩⟩, ⟨.polynomial 57, [8, 36, 91], ⟨34, true, (365397/1000000)⟩⟩, ⟨.polynomial 32, [103, 5, 10], ⟨56, true, (355441/1000000)⟩⟩, ⟨.polynomial 66, [104, 5, 32], ⟨58, true, (390727/1000000)⟩⟩, ⟨.polynomial 67, [9, 100, 94], ⟨234, true, (285437/1000000)⟩⟩, ⟨.polynomial 33, [99, 4, 85], ⟨125, true, (91331/250000)⟩⟩, ⟨.polynomial 68, [40, 98, 17], ⟨258, true, (77561/200000)⟩⟩]
def state34 : List Endpoint := [⟨258, true, (77561/200000)⟩, ⟨125, true, (91331/250000)⟩, ⟨234, true, (285437/1000000)⟩, ⟨58, true, (390727/1000000)⟩, ⟨56, true, (355441/1000000)⟩, ⟨34, true, (365397/1000000)⟩, ⟨127, true, (44831/250000)⟩, ⟨17, true, (97279/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨258, true, (77561/200000)⟩, ⟨125, true, (91331/250000)⟩, ⟨234, true, (285437/1000000)⟩, ⟨58, true, (390727/1000000)⟩, ⟨56, true, (355441/1000000)⟩, ⟨34, true, (365397/1000000)⟩, ⟨127, true, (44831/250000)⟩, ⟨17, true, (97279/1000000)⟩, ⟨237, true, (35111/125000)⟩, ⟨78, true, (23291/125000)⟩, ⟨126, true, (135611/500000)⟩, ⟨467, true, (37527/250000)⟩, ⟨378, false, (479173/1000000)⟩, ⟨456, true, (74103/500000)⟩, ⟨123, true, (71329/250000)⟩, ⟨59, true, (105273/1000000)⟩, ⟨28, true, (356291/1000000)⟩, ⟨25, true, (198069/500000)⟩, ⟨168, true, (101971/1000000)⟩, ⟨178, true, (59529/500000)⟩, ⟨357, true, (116759/1000000)⟩, ⟨37, true, (121617/500000)⟩, ⟨26, true, (170291/1000000)⟩, ⟨189, true, (46543/500000)⟩, ⟨14, true, (132483/1000000)⟩, ⟨169, true, (47161/500000)⟩, ⟨179, true, (18787/200000)⟩, ⟨146, false, (45071/100000)⟩, ⟨478, true, (26297/200000)⟩, ⟨136, true, (65291/500000)⟩, ⟨48, true, (24067/125000)⟩, ⟨347, false, (264077/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (5554806429/8000000000)⟩, ⟨158, false, (825772445497/1000000000000)⟩, ⟨145, false, (468923/1000000)⟩, ⟨358, false, (29385426913/62500000000)⟩, ⟨129, false, (8854061767/20000000000)⟩, ⟨127, false, (922170577511/1568750000000)⟩, ⟨258, false, (5150511939/6250000000)⟩, ⟨124, false, (54757/62500)⟩, ⟨245, false, (65906042421/100000000000)⟩, ⟨234, false, (41104053891/62500000000)⟩, ⟨38, false, (565730616171/1000000000000)⟩, ⟨35, false, (876373/1000000)⟩, ⟨29, false, (9260234821/20000000000)⟩, ⟨28, false, (57320349071/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (530366179793/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (531077/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (531077/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529849483459/1000000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 16, 17, 19, 21, 22, 30, 31, 33, 34, 35, 38, 40, 44, 46, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 34, [10, 64, 18], ⟨128, true, (466193/1000000)⟩⟩, ⟨.polynomial 35, [63, 60, 12], ⟨347, true, (84027/250000)⟩⟩, ⟨.polynomial 58, [19, 74, 77, 17, 47], ⟨15, true, (12589/125000)⟩⟩, ⟨.polynomial 38, [8, 62, 24, 65, 34], ⟨36, true, (10717/100000)⟩⟩, ⟨.polynomial 59, [6, 63, 12, 66, 35], ⟨236, true, (99721/1000000)⟩⟩, ⟨.polynomial 41, [10, 59, 29, 3, 37], ⟨47, true, (108891/1000000)⟩⟩, ⟨.polynomial 60, [75, 19, 74, 63, 33], ⟨245, true, (116101/500000)⟩⟩, ⟨.polynomial 45, [82, 30, 79, 6, 44], ⟨18, true, (117489/1000000)⟩⟩]
def state35 : List Endpoint := [⟨18, true, (117489/1000000)⟩, ⟨245, true, (116101/500000)⟩, ⟨47, true, (108891/1000000)⟩, ⟨236, true, (99721/1000000)⟩, ⟨36, true, (10717/100000)⟩, ⟨15, true, (12589/125000)⟩, ⟨347, true, (84027/250000)⟩, ⟨128, true, (466193/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 71, [7, 34, 73, 27, 46], ⟨189, true, (23333/250000)⟩⟩, ⟨.polynomial 69, [12, 73, 80, 9, 55], ⟨568, true, (126313/1000000)⟩⟩, ⟨.polynomial 12, [3, 81, 65, 32, 77, 14, 49], ⟨46, true, (518/3125)⟩⟩, ⟨.polynomial 46, [4, 40, 24, 25, 79, 71, 43], ⟨256, true, (169113/1000000)⟩⟩, ⟨.polynomial 14, [76, 33, 83, 20, 28, 71, 24], ⟨26, true, (85437/500000)⟩⟩, ⟨.polynomial 15, [30, 67, 79, 37, 86, 82, 48], ⟨27, true, (105083/500000)⟩⟩, ⟨.polynomial 16, [88, 68, 34, 38, 87, 77, 49], ⟨37, true, (243397/1000000)⟩⟩, ⟨.polynomial 61, [75, 83, 16, 77, 29, 28, 42], ⟨235, true, (278637/1000000)⟩⟩]
def state36 : List Endpoint := [⟨235, true, (278637/1000000)⟩, ⟨37, true, (243397/1000000)⟩, ⟨27, true, (105083/500000)⟩, ⟨26, true, (85437/500000)⟩, ⟨256, true, (169113/1000000)⟩, ⟨46, true, (518/3125)⟩, ⟨568, true, (126313/1000000)⟩, ⟨189, true, (23333/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 49, [83, 89, 46, 82, 32, 72, 64], ⟨578, true, (13947/125000)⟩⟩, ⟨.polynomial 19, [19, 69, 80, 83, 31, 73, 57], ⟨357, true, (731/6250)⟩⟩, ⟨.polynomial 70, [73, 24, 18, 72, 85, 70, 59], ⟨178, true, (119397/1000000)⟩⟩, ⟨.polynomial 51, [20, 68, 18, 69, 19, 45, 53], ⟨279, true, (137761/1000000)⟩⟩, ⟨.polynomial 22, [6, 93, 86], ⟨25, true, (198083/500000)⟩⟩, ⟨.polynomial 23, [8, 92, 85], ⟨28, true, (178437/500000)⟩⟩, ⟨.polynomial 52, [18, 11, 84], ⟨34, true, (36593/100000)⟩⟩, ⟨.polynomial 24, [17, 96, 79], ⟨45, true, (294891/1000000)⟩⟩]
def state37 : List Endpoint := [⟨45, true, (294891/1000000)⟩, ⟨34, true, (36593/100000)⟩, ⟨28, true, (178437/500000)⟩, ⟨25, true, (198083/500000)⟩, ⟨279, true, (137761/1000000)⟩, ⟨178, true, (119397/1000000)⟩, ⟨357, true, (731/6250)⟩, ⟨578, true, (13947/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 53, [97, 33, 7], ⟨58, true, (48863/125000)⟩⟩, ⟨.polynomial 63, [20, 93, 87], ⟨234, true, (285721/1000000)⟩⟩, ⟨.polynomial 54, [14, 90, 16], ⟨258, true, (194213/500000)⟩⟩, ⟨.polynomial 55, [93, 7, 77], ⟨259, true, (323761/1000000)⟩⟩, ⟨.polynomial 56, [0, 75], ⟨59, true, (26347/250000)⟩⟩, ⟨.polynomial 27, [3], ⟨123, true, (285721/1000000)⟩⟩, ⟨.polynomial 65, [27], ⟨13, true, (12589/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [77, 95, 102, 18, 7, 24, 86], ⟨456, true, (7417/50000)⟩⟩]
def state38 : List Endpoint := [⟨456, true, (7417/50000)⟩, ⟨13, true, (12589/125000)⟩, ⟨123, true, (285721/1000000)⟩, ⟨59, true, (26347/250000)⟩, ⟨259, true, (323761/1000000)⟩, ⟨258, true, (194213/500000)⟩, ⟨234, true, (285721/1000000)⟩, ⟨58, true, (48863/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [78, 96, 103, 19, 7, 5], ⟨568, true, (126443/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [77, 15, 106, 18, 76, 69], ⟨378, false, (95831/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [77, 92, 105, 30, 28, 32, 62], ⟨467, true, (150523/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [77, 97, 103, 30, 101, 17, 91], ⟨567, true, (24097/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [67, 1, 95, 98, 13, 21], ⟨36, true, (107293/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [68, 2, 96, 99, 6, 61, 44], ⟨16, true, (13057/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [69, 3, 97, 100, 12, 46], ⟨236, true, (99771/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [70, 4, 98, 101, 9, 108, 45], ⟨126, true, (54317/200000)⟩⟩]
def state39 : List Endpoint := [⟨126, true, (54317/200000)⟩, ⟨236, true, (99771/1000000)⟩, ⟨16, true, (13057/125000)⟩, ⟨36, true, (107293/1000000)⟩, ⟨567, true, (24097/250000)⟩, ⟨467, true, (150523/1000000)⟩, ⟨378, false, (95831/200000)⟩, ⟨568, true, (126443/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨126, true, (54317/200000)⟩, ⟨236, true, (99771/1000000)⟩, ⟨16, true, (13057/125000)⟩, ⟨36, true, (107293/1000000)⟩, ⟨567, true, (24097/250000)⟩, ⟨467, true, (150523/1000000)⟩, ⟨378, false, (95831/200000)⟩, ⟨568, true, (126443/1000000)⟩, ⟨456, true, (7417/50000)⟩, ⟨123, true, (285721/1000000)⟩, ⟨59, true, (26347/250000)⟩, ⟨234, true, (285721/1000000)⟩, ⟨58, true, (48863/125000)⟩, ⟨28, true, (178437/500000)⟩, ⟨25, true, (198083/500000)⟩, ⟨178, true, (119397/1000000)⟩, ⟨357, true, (731/6250)⟩, ⟨578, true, (13947/125000)⟩, ⟨235, true, (278637/1000000)⟩, ⟨37, true, (243397/1000000)⟩, ⟨26, true, (85437/500000)⟩, ⟨256, true, (169113/1000000)⟩, ⟨46, true, (518/3125)⟩, ⟨189, true, (23333/250000)⟩, ⟨18, true, (117489/1000000)⟩, ⟨15, true, (12589/125000)⟩, ⟨128, true, (466193/1000000)⟩, ⟨125, true, (91331/250000)⟩, ⟨56, true, (355441/1000000)⟩, ⟨168, true, (101971/1000000)⟩, ⟨14, true, (132483/1000000)⟩, ⟨169, true, (47161/500000)⟩, ⟨179, true, (18787/200000)⟩, ⟨146, false, (45071/100000)⟩, ⟨478, true, (26297/200000)⟩, ⟨136, true, (65291/500000)⟩, ⟨48, true, (24067/125000)⟩, ⟨347, false, (264077/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (5554806429/8000000000)⟩, ⟨158, false, (825772445497/1000000000000)⟩, ⟨145, false, (468923/1000000)⟩, ⟨358, false, (29385426913/62500000000)⟩, ⟨129, false, (8854061767/20000000000)⟩, ⟨127, false, (922170577511/1568750000000)⟩, ⟨258, false, (5150511939/6250000000)⟩, ⟨124, false, (54757/62500)⟩, ⟨234, false, (41104053891/62500000000)⟩, ⟨38, false, (565730616171/1000000000000)⟩, ⟨35, false, (876373/1000000)⟩, ⟨29, false, (9260234821/20000000000)⟩, ⟨28, false, (57320349071/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (530366179793/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (531077/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (531077/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529849483459/1000000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 14, 15, 18, 19, 21, 22, 23, 24, 25, 27, 28, 29, 31, 32, 37, 39, 41, 44, 58, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [41, 57, 59, 61, 22, 28, 2], ⟨67, true, (166391/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [42, 58, 60, 62, 37, 13, 25], ⟨78, true, (93299/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [43, 59, 61, 63, 13, 20, 11], ⟨237, true, (140723/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [42, 57, 58, 20, 28, 27, 80], ⟨17, true, (3041/31250)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [43, 58, 59, 21, 31, 30, 74], ⟨127, true, (179459/1000000)⟩⟩, ⟨.polynomial 57, [8, 27, 72], ⟨34, true, (366053/1000000)⟩⟩, ⟨.polynomial 32, [84, 5, 10], ⟨56, true, (355779/1000000)⟩⟩, ⟨.polynomial 66, [85, 5, 24], ⟨58, true, (195587/500000)⟩⟩]
def state40 : List Endpoint := [⟨58, true, (195587/500000)⟩, ⟨56, true, (355779/1000000)⟩, ⟨34, true, (366053/1000000)⟩, ⟨127, true, (179459/1000000)⟩, ⟨17, true, (3041/31250)⟩, ⟨237, true, (140723/500000)⟩, ⟨78, true, (93299/500000)⟩, ⟨67, true, (166391/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 67, [9, 81, 75], ⟨234, true, (285771/1000000)⟩⟩, ⟨.polynomial 33, [80, 4, 66], ⟨125, true, (365459/1000000)⟩⟩, ⟨.polynomial 68, [31, 79, 17], ⟨258, true, (97139/250000)⟩⟩, ⟨.polynomial 34, [11, 80, 40], ⟨128, true, (116639/250000)⟩⟩, ⟨.polynomial 35, [79, 76, 17], ⟨347, true, (336523/1000000)⟩⟩, ⟨.polynomial 58, [27, 90, 93, 23, 63], ⟨15, true, (100741/1000000)⟩⟩, ⟨.polynomial 38, [8, 78, 33, 81, 51], ⟨36, true, (21463/200000)⟩⟩, ⟨.polynomial 59, [6, 79, 12, 82, 52], ⟨236, true, (49939/500000)⟩⟩]
def state41 : List Endpoint := [⟨236, true, (49939/500000)⟩, ⟨36, true, (21463/200000)⟩, ⟨15, true, (100741/1000000)⟩, ⟨347, true, (336523/1000000)⟩, ⟨128, true, (116639/250000)⟩, ⟨258, true, (97139/250000)⟩, ⟨125, true, (365459/1000000)⟩, ⟨234, true, (285771/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 41, [10, 75, 46, 3, 54], ⟨47, true, (27263/250000)⟩⟩, ⟨.polynomial 60, [91, 25, 90, 79, 50], ⟨245, true, (232359/1000000)⟩⟩, ⟨.polynomial 45, [98, 41, 95, 6, 61], ⟨18, true, (117617/1000000)⟩⟩, ⟨.polynomial 71, [7, 51, 89, 34, 63], ⟨189, true, (93443/1000000)⟩⟩, ⟨.polynomial 69, [12, 89, 96, 9, 71], ⟨568, true, (31627/250000)⟩⟩, ⟨.polynomial 12, [3, 97, 81, 41, 93, 14, 66], ⟨46, true, (82979/500000)⟩⟩, ⟨.polynomial 46, [4, 57, 30, 31, 95, 87, 60], ⟨256, true, (84639/500000)⟩⟩, ⟨.polynomial 14, [92, 42, 99, 20, 36, 87, 29], ⟨26, true, (171133/1000000)⟩⟩]
def state42 : List Endpoint := [⟨26, true, (171133/1000000)⟩, ⟨256, true, (84639/500000)⟩, ⟨46, true, (82979/500000)⟩, ⟨568, true, (31627/250000)⟩, ⟨189, true, (93443/1000000)⟩, ⟨18, true, (117617/1000000)⟩, ⟨245, true, (232359/1000000)⟩, ⟨47, true, (27263/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 15, [38, 83, 95, 54, 102, 98, 65], ⟨27, true, (52543/250000)⟩⟩, ⟨.polynomial 16, [104, 84, 41, 55, 103, 93, 66], ⟨37, true, (121727/500000)⟩⟩, ⟨.polynomial 61, [91, 99, 16, 93, 35, 34, 59], ⟨235, true, (278883/1000000)⟩⟩, ⟨.polynomial 49, [99, 105, 63, 98, 40, 88, 80], ⟨578, true, (22331/200000)⟩⟩, ⟨.polynomial 19, [19, 85, 96, 99, 37, 89, 74], ⟨357, true, (58519/500000)⟩⟩, ⟨.polynomial 51, [19, 83, 17, 84, 18, 61, 69], ⟨279, true, (68951/500000)⟩⟩, ⟨.polynomial 22, [5, 108, 101], ⟨25, true, (99043/250000)⟩⟩, ⟨.polynomial 23, [7, 107, 100], ⟨28, true, (357133/1000000)⟩⟩]
def state43 : List Endpoint := [⟨28, true, (357133/1000000)⟩, ⟨25, true, (99043/250000)⟩, ⟨279, true, (68951/500000)⟩, ⟨357, true, (58519/500000)⟩, ⟨578, true, (22331/200000)⟩, ⟨235, true, (278883/1000000)⟩, ⟨37, true, (121727/500000)⟩, ⟨27, true, (52543/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨28, true, (357133/1000000)⟩, ⟨25, true, (99043/250000)⟩, ⟨279, true, (68951/500000)⟩, ⟨357, true, (58519/500000)⟩, ⟨578, true, (22331/200000)⟩, ⟨235, true, (278883/1000000)⟩, ⟨37, true, (121727/500000)⟩, ⟨26, true, (171133/1000000)⟩, ⟨256, true, (84639/500000)⟩, ⟨46, true, (82979/500000)⟩, ⟨568, true, (31627/250000)⟩, ⟨189, true, (93443/1000000)⟩, ⟨18, true, (117617/1000000)⟩, ⟨245, true, (232359/1000000)⟩, ⟨47, true, (27263/250000)⟩, ⟨236, true, (49939/500000)⟩, ⟨36, true, (21463/200000)⟩, ⟨15, true, (100741/1000000)⟩, ⟨347, true, (336523/1000000)⟩, ⟨128, true, (116639/250000)⟩, ⟨125, true, (365459/1000000)⟩, ⟨56, true, (355779/1000000)⟩, ⟨127, true, (179459/1000000)⟩, ⟨17, true, (3041/31250)⟩, ⟨237, true, (140723/500000)⟩, ⟨78, true, (93299/500000)⟩, ⟨168, true, (101971/1000000)⟩, ⟨14, true, (132483/1000000)⟩, ⟨169, true, (47161/500000)⟩, ⟨146, false, (45071/100000)⟩, ⟨478, true, (26297/200000)⟩, ⟨136, true, (65291/500000)⟩, ⟨48, true, (24067/125000)⟩, ⟨347, false, (264077/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (5554806429/8000000000)⟩, ⟨145, false, (468923/1000000)⟩, ⟨358, false, (29385426913/62500000000)⟩, ⟨129, false, (8854061767/20000000000)⟩, ⟨258, false, (5150511939/6250000000)⟩, ⟨124, false, (54757/62500)⟩, ⟨234, false, (41104053891/62500000000)⟩, ⟨38, false, (565730616171/1000000000000)⟩, ⟨35, false, (876373/1000000)⟩, ⟨29, false, (9260234821/20000000000)⟩, ⟨28, false, (57320349071/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (530366179793/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (531077/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (531077/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529849483459/1000000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 25, 27, 28, 29, 30, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 52, [16, 9, 61], ⟨34, true, (366273/1000000)⟩⟩, ⟨.polynomial 24, [15, 73, 56], ⟨45, true, (73763/250000)⟩⟩, ⟨.polynomial 53, [74, 27, 6], ⟨58, true, (391253/1000000)⟩⟩, ⟨.polynomial 63, [18, 70, 64], ⟨234, true, (142939/500000)⟩⟩, ⟨.polynomial 54, [12, 67, 14], ⟨258, true, (194393/500000)⟩⟩, ⟨.polynomial 55, [70, 7, 54], ⟨259, true, (161951/500000)⟩⟩, ⟨.polynomial 56, [0, 52], ⟨59, true, (52717/500000)⟩⟩, ⟨.polynomial 27, [3], ⟨123, true, (142939/500000)⟩⟩]
def state44 : List Endpoint := [⟨123, true, (142939/500000)⟩, ⟨59, true, (52717/500000)⟩, ⟨259, true, (161951/500000)⟩, ⟨258, true, (194393/500000)⟩, ⟨234, true, (142939/500000)⟩, ⟨58, true, (391253/1000000)⟩, ⟨45, true, (73763/250000)⟩, ⟨34, true, (366273/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 65, [25], ⟨13, true, (100741/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [54, 72, 79, 16, 7, 22, 63], ⟨456, true, (18549/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [55, 73, 80, 17, 7, 5], ⟨568, true, (63279/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [54, 14, 83, 17, 53, 48], ⟨378, false, (479149/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [54, 69, 82, 28, 26, 30, 42], ⟨467, true, (150701/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [54, 74, 80, 28, 78, 16, 68], ⟨567, true, (96399/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [47, 1, 72, 75, 13, 20], ⟨36, true, (107363/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [48, 2, 73, 76, 6, 42, 38], ⟨16, true, (104483/1000000)⟩⟩]
def state45 : List Endpoint := [⟨16, true, (104483/1000000)⟩, ⟨36, true, (107363/1000000)⟩, ⟨567, true, (96399/1000000)⟩, ⟨467, true, (150701/1000000)⟩, ⟨378, false, (479149/1000000)⟩, ⟨568, true, (63279/500000)⟩, ⟨456, true, (18549/125000)⟩, ⟨13, true, (100741/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [49, 3, 74, 77, 12, 40], ⟨236, true, (99897/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [50, 4, 75, 78, 9, 85, 39], ⟨126, true, (135869/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [54, 69, 71, 73, 27, 39, 2], ⟨67, true, (166513/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [55, 70, 72, 74, 51, 16, 31], ⟨78, true, (23343/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [56, 71, 73, 75, 16, 25, 12], ⟨237, true, (281657/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [56, 69, 70, 25, 38, 33, 92], ⟨17, true, (97333/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [57, 70, 71, 26, 42, 41, 86], ⟨127, true, (7181/40000)⟩⟩, ⟨.polynomial 57, [8, 32, 84], ⟨34, true, (366321/1000000)⟩⟩]
def state46 : List Endpoint := [⟨34, true, (366321/1000000)⟩, ⟨127, true, (7181/40000)⟩, ⟨17, true, (97333/1000000)⟩, ⟨237, true, (281657/1000000)⟩, ⟨78, true, (23343/125000)⟩, ⟨67, true, (166513/1000000)⟩, ⟨126, true, (135869/500000)⟩, ⟨236, true, (99897/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 32, [96, 5, 10], ⟨56, true, (44489/125000)⟩⟩, ⟨.polynomial 66, [97, 5, 29], ⟨58, true, (391399/1000000)⟩⟩, ⟨.polynomial 67, [9, 93, 87], ⟨234, true, (285897/1000000)⟩⟩, ⟨.polynomial 33, [92, 4, 78], ⟨125, true, (14621/40000)⟩⟩, ⟨.polynomial 68, [36, 91, 17], ⟨258, true, (97209/250000)⟩⟩, ⟨.polynomial 34, [11, 92, 55], ⟨128, true, (466709/1000000)⟩⟩, ⟨.polynomial 35, [91, 88, 17], ⟨347, true, (336701/1000000)⟩⟩, ⟨.polynomial 58, [32, 102, 105, 24, 75], ⟨15, true, (100751/1000000)⟩⟩]
def state47 : List Endpoint := [⟨15, true, (100751/1000000)⟩, ⟨347, true, (336701/1000000)⟩, ⟨128, true, (466709/1000000)⟩, ⟨258, true, (97209/250000)⟩, ⟨125, true, (14621/40000)⟩, ⟨234, true, (285897/1000000)⟩, ⟨58, true, (391399/1000000)⟩, ⟨56, true, (44489/125000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨15, true, (100751/1000000)⟩, ⟨347, true, (336701/1000000)⟩, ⟨128, true, (466709/1000000)⟩, ⟨258, true, (97209/250000)⟩, ⟨125, true, (14621/40000)⟩, ⟨234, true, (285897/1000000)⟩, ⟨58, true, (391399/1000000)⟩, ⟨56, true, (44489/125000)⟩, ⟨34, true, (366321/1000000)⟩, ⟨17, true, (97333/1000000)⟩, ⟨237, true, (281657/1000000)⟩, ⟨78, true, (23343/125000)⟩, ⟨378, false, (479149/1000000)⟩, ⟨456, true, (18549/125000)⟩, ⟨123, true, (142939/500000)⟩, ⟨28, true, (357133/1000000)⟩, ⟨357, true, (58519/500000)⟩, ⟨37, true, (121727/500000)⟩, ⟨26, true, (171133/1000000)⟩, ⟨189, true, (93443/1000000)⟩, ⟨168, true, (101971/1000000)⟩, ⟨14, true, (132483/1000000)⟩, ⟨169, true, (47161/500000)⟩, ⟨146, false, (45071/100000)⟩, ⟨478, true, (26297/200000)⟩, ⟨136, true, (65291/500000)⟩, ⟨48, true, (24067/125000)⟩, ⟨347, false, (264077/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (5554806429/8000000000)⟩, ⟨145, false, (468923/1000000)⟩, ⟨358, false, (29385426913/62500000000)⟩, ⟨129, false, (8854061767/20000000000)⟩, ⟨258, false, (5150511939/6250000000)⟩, ⟨124, false, (54757/62500)⟩, ⟨234, false, (41104053891/62500000000)⟩, ⟨38, false, (565730616171/1000000000000)⟩, ⟨35, false, (876373/1000000)⟩, ⟨28, false, (57320349071/100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (530366179793/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (531077/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (531077/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529849483459/1000000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 20, 22, 24, 32, 35, 38, 39, 43, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 38, [8, 50, 17, 53, 27], ⟨36, true, (26843/250000)⟩⟩, ⟨.polynomial 59, [6, 51, 11, 54, 28], ⟨236, true, (99937/1000000)⟩⟩, ⟨.polynomial 41, [10, 47, 23, 3, 30], ⟨47, true, (109119/1000000)⟩⟩, ⟨.polynomial 60, [63, 16, 62, 51, 26], ⟨245, true, (232421/1000000)⟩⟩, ⟨.polynomial 45, [70, 23, 67, 6, 36], ⟨18, true, (14709/125000)⟩⟩, ⟨.polynomial 69, [11, 60, 67, 8, 43], ⟨568, true, (12659/100000)⟩⟩, ⟨.polynomial 12, [2, 68, 52, 24, 64, 13, 39], ⟨46, true, (166039/1000000)⟩⟩, ⟨.polynomial 46, [3, 32, 20, 21, 66, 58, 35], ⟨256, true, (84671/500000)⟩⟩]
def state48 : List Endpoint := [⟨256, true, (84671/500000)⟩, ⟨46, true, (166039/1000000)⟩, ⟨568, true, (12659/100000)⟩, ⟨18, true, (14709/125000)⟩, ⟨245, true, (232421/1000000)⟩, ⟨47, true, (109119/1000000)⟩, ⟨236, true, (99937/1000000)⟩, ⟨36, true, (26843/250000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 14, [63, 25, 70, 18, 23, 58, 20], ⟨26, true, (85619/500000)⟩⟩, ⟨.polynomial 16, [74, 54, 25, 30, 73, 63, 39], ⟨37, true, (60869/250000)⟩⟩, ⟨.polynomial 61, [61, 69, 14, 63, 24, 23, 33], ⟨235, true, (278981/1000000)⟩⟩, ⟨.polynomial 49, [69, 75, 37, 68, 26, 58, 50], ⟨578, true, (11169/100000)⟩⟩, ⟨.polynomial 19, [17, 55, 66, 69, 26, 59, 46], ⟨357, true, (29267/250000)⟩⟩, ⟨.polynomial 23, [4, 75, 68], ⟨28, true, (178619/500000)⟩⟩, ⟨.polynomial 52, [13, 7, 67], ⟨34, true, (366411/1000000)⟩⟩, ⟨.polynomial 24, [12, 79, 62], ⟨45, true, (295119/1000000)⟩⟩]
def state49 : List Endpoint := [⟨45, true, (295119/1000000)⟩, ⟨34, true, (366411/1000000)⟩, ⟨28, true, (178619/500000)⟩, ⟨357, true, (29267/250000)⟩, ⟨578, true, (11169/100000)⟩, ⟨235, true, (278981/1000000)⟩, ⟨37, true, (60869/250000)⟩, ⟨26, true, (85619/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 53, [80, 27, 4], ⟨58, true, (195717/500000)⟩⟩, ⟨.polynomial 63, [15, 76, 70], ⟨234, true, (285937/1000000)⟩⟩, ⟨.polynomial 54, [10, 73, 12], ⟨258, true, (97233/250000)⟩⟩, ⟨.polynomial 27, [1], ⟨123, true, (285937/1000000)⟩⟩, ⟨.polynomial 65, [20], ⟨13, true, (100751/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [59, 76, 83, 12, 5, 17, 67], ⟨456, true, (148413/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [60, 77, 84, 13, 5, 3], ⟨568, true, (126611/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [60, 10, 87, 13, 59, 54], ⟨378, false, (239573/500000)⟩⟩]
def state50 : List Endpoint := [⟨378, false, (239573/500000)⟩, ⟨568, true, (126611/1000000)⟩, ⟨456, true, (148413/1000000)⟩, ⟨13, true, (100751/1000000)⟩, ⟨123, true, (285937/1000000)⟩, ⟨258, true, (97233/250000)⟩, ⟨234, true, (285937/1000000)⟩, ⟨58, true, (195717/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [60, 73, 86, 23, 21, 25, 48], ⟨467, true, (6031/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [60, 78, 84, 23, 82, 12, 72], ⟨567, true, (96403/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [53, 1, 76, 79, 11, 16], ⟨36, true, (107391/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [54, 2, 77, 80, 6, 48, 36], ⟨16, true, (52249/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [55, 3, 78, 81, 10, 38], ⟨236, true, (12493/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [59, 72, 74, 76, 22, 36, 1], ⟨67, true, (33313/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [60, 73, 75, 77, 56, 13, 25], ⟨78, true, (186813/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [61, 74, 76, 78, 13, 20, 11], ⟨237, true, (14087/50000)⟩⟩]
def state51 : List Endpoint := [⟨237, true, (14087/50000)⟩, ⟨78, true, (186813/1000000)⟩, ⟨67, true, (33313/200000)⟩, ⟨236, true, (12493/125000)⟩, ⟨16, true, (52249/500000)⟩, ⟨36, true, (107391/1000000)⟩, ⟨567, true, (96403/1000000)⟩, ⟨467, true, (6031/40000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨237, true, (14087/50000)⟩, ⟨78, true, (186813/1000000)⟩, ⟨67, true, (33313/200000)⟩, ⟨236, true, (12493/125000)⟩, ⟨36, true, (107391/1000000)⟩, ⟨567, true, (96403/1000000)⟩, ⟨467, true, (6031/40000)⟩, ⟨378, false, (239573/500000)⟩, ⟨568, true, (126611/1000000)⟩, ⟨456, true, (148413/1000000)⟩, ⟨123, true, (285937/1000000)⟩, ⟨28, true, (178619/500000)⟩, ⟨357, true, (29267/250000)⟩, ⟨578, true, (11169/100000)⟩, ⟨37, true, (60869/250000)⟩, ⟨26, true, (85619/500000)⟩, ⟨256, true, (84671/500000)⟩, ⟨46, true, (166039/1000000)⟩, ⟨128, true, (466709/1000000)⟩, ⟨125, true, (14621/40000)⟩, ⟨168, true, (101971/1000000)⟩, ⟨14, true, (132483/1000000)⟩, ⟨169, true, (47161/500000)⟩, ⟨146, false, (45071/100000)⟩, ⟨478, true, (26297/200000)⟩, ⟨136, true, (65291/500000)⟩, ⟨48, true, (24067/125000)⟩, ⟨347, false, (264077/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (5554806429/8000000000)⟩, ⟨145, false, (468923/1000000)⟩, ⟨258, false, (5150511939/6250000000)⟩, ⟨234, false, (41104053891/62500000000)⟩, ⟨38, false, (565730616171/1000000000000)⟩, ⟨28, false, (57320349071/100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (530366179793/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (531077/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (531077/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529849483459/1000000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 18, 19, 20, 22, 23, 24, 25, 34, 36, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 65, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [29, 36, 37, 13, 19, 18, 52], ⟨127, true, (35911/200000)⟩⟩, ⟨.polynomial 57, [5, 18, 50], ⟨34, true, (36643/100000)⟩⟩, ⟨.polynomial 32, [62, 4, 7], ⟨56, true, (5562/15625)⟩⟩, ⟨.polynomial 66, [63, 4, 16], ⟨58, true, (391503/1000000)⟩⟩, ⟨.polynomial 67, [7, 59, 53], ⟨234, true, (35743/125000)⟩⟩, ⟨.polynomial 33, [58, 4, 44], ⟨125, true, (73111/200000)⟩⟩, ⟨.polynomial 68, [22, 57, 14], ⟨258, true, (388953/1000000)⟩⟩, ⟨.polynomial 35, [56, 53, 13], ⟨347, true, (13471/40000)⟩⟩]
def state52 : List Endpoint := [⟨347, true, (13471/40000)⟩, ⟨258, true, (388953/1000000)⟩, ⟨125, true, (73111/200000)⟩, ⟨234, true, (35743/125000)⟩, ⟨58, true, (391503/1000000)⟩, ⟨56, true, (5562/15625)⟩, ⟨34, true, (36643/100000)⟩, ⟨127, true, (35911/200000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 38, [6, 54, 22, 57, 35], ⟨36, true, (21479/200000)⟩⟩, ⟨.polynomial 59, [4, 55, 9, 58, 36], ⟨236, true, (2499/25000)⟩⟩, ⟨.polynomial 41, [8, 51, 31, 2, 38], ⟨47, true, (54573/500000)⟩⟩, ⟨.polynomial 60, [67, 20, 66, 55, 34], ⟨245, true, (46489/200000)⟩⟩, ⟨.polynomial 69, [8, 63, 70, 5, 46], ⟨568, true, (1013/8000)⟩⟩, ⟨.polynomial 12, [1, 71, 55, 28, 67, 10, 44], ⟨46, true, (20759/125000)⟩⟩, ⟨.polynomial 46, [2, 39, 23, 24, 69, 61, 42], ⟨256, true, (169367/1000000)⟩⟩, ⟨.polynomial 14, [66, 29, 73, 15, 26, 61, 22], ⟨26, true, (2141/12500)⟩⟩]
def state53 : List Endpoint := [⟨26, true, (2141/12500)⟩, ⟨256, true, (169367/1000000)⟩, ⟨46, true, (20759/125000)⟩, ⟨568, true, (1013/8000)⟩, ⟨245, true, (46489/200000)⟩, ⟨47, true, (54573/500000)⟩, ⟨236, true, (2499/25000)⟩, ⟨36, true, (21479/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 16, [77, 57, 28, 37, 76, 66, 46], ⟨37, true, (60871/250000)⟩⟩, ⟨.polynomial 61, [64, 72, 11, 66, 27, 26, 40], ⟨235, true, (13951/50000)⟩⟩, ⟨.polynomial 49, [72, 78, 44, 71, 29, 61, 53], ⟨578, true, (13963/125000)⟩⟩, ⟨.polynomial 23, [3, 77, 70], ⟨28, true, (2233/6250)⟩⟩, ⟨.polynomial 52, [11, 6, 69], ⟨34, true, (366467/1000000)⟩⟩, ⟨.polynomial 53, [81, 22, 2], ⟨58, true, (391517/1000000)⟩⟩, ⟨.polynomial 63, [12, 77, 71], ⟨234, true, (7149/25000)⟩⟩, ⟨.polynomial 54, [8, 74, 10], ⟨258, true, (6078/15625)⟩⟩]
def state54 : List Endpoint := [⟨258, true, (6078/15625)⟩, ⟨234, true, (7149/25000)⟩, ⟨58, true, (391517/1000000)⟩, ⟨34, true, (366467/1000000)⟩, ⟨28, true, (2233/6250)⟩, ⟨578, true, (13963/125000)⟩, ⟨235, true, (13951/50000)⟩, ⟨37, true, (60871/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨258, true, (6078/15625)⟩, ⟨234, true, (7149/25000)⟩, ⟨58, true, (391517/1000000)⟩, ⟨34, true, (366467/1000000)⟩, ⟨28, true, (2233/6250)⟩, ⟨578, true, (13963/125000)⟩, ⟨235, true, (13951/50000)⟩, ⟨37, true, (60871/250000)⟩, ⟨26, true, (2141/12500)⟩, ⟨46, true, (20759/125000)⟩, ⟨47, true, (54573/500000)⟩, ⟨236, true, (2499/25000)⟩, ⟨36, true, (21479/200000)⟩, ⟨347, true, (13471/40000)⟩, ⟨125, true, (73111/200000)⟩, ⟨237, true, (14087/50000)⟩, ⟨378, false, (239573/500000)⟩, ⟨168, true, (101971/1000000)⟩, ⟨14, true, (132483/1000000)⟩, ⟨169, true, (47161/500000)⟩, ⟨478, true, (26297/200000)⟩, ⟨347, false, (264077/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (5554806429/8000000000)⟩, ⟨145, false, (468923/1000000)⟩, ⟨234, false, (41104053891/62500000000)⟩, ⟨38, false, (565730616171/1000000000000)⟩, ⟨28, false, (57320349071/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (530366179793/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (531077/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 13, 14, 15, 16, 18, 24, 31, 44, 45, 46, 48, 51, 52, 53, 54, 56, 57, 58, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 75, 78, 79, 80, 81, 82, 83, 84, 86] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 27, [1], ⟨123, true, (7149/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [28, 42, 47, 9, 3, 1], ⟨568, true, (63317/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [28, 38, 48, 14, 12, 15, 22], ⟨467, true, (75403/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [28, 43, 46, 14, 17, 41, 38], ⟨156, true, (65357/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [25, 1, 41, 44, 7, 11], ⟨36, true, (107403/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [26, 2, 42, 45, 6, 20], ⟨236, true, (99963/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [30, 37, 39, 40, 7, 12, 5], ⟨237, true, (70443/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [31, 38, 40, 41, 39, 5, 24], ⟨678, true, (101449/1000000)⟩⟩]
def state55 : List Endpoint := [⟨678, true, (101449/1000000)⟩, ⟨237, true, (70443/250000)⟩, ⟨236, true, (99963/1000000)⟩, ⟨36, true, (107403/1000000)⟩, ⟨156, true, (65357/200000)⟩, ⟨467, true, (75403/500000)⟩, ⟨568, true, (63317/500000)⟩, ⟨123, true, (7149/25000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [31, 36, 37, 13, 4, 25, 27], ⟨167, true, (63241/500000)⟩⟩, ⟨.polynomial 57, [4, 18, 49], ⟨34, true, (14659/40000)⟩⟩, ⟨.polynomial 67, [4, 53, 50], ⟨234, true, (285963/1000000)⟩⟩, ⟨.polynomial 35, [51, 48, 8], ⟨347, true, (168403/500000)⟩⟩, ⟨.polynomial 37, [49, 48, 4], ⟨378, true, (287449/1000000)⟩⟩, ⟨.polynomial 38, [3, 50, 20, 53, 34], ⟨36, true, (26851/250000)⟩⟩, ⟨.polynomial 59, [3, 51, 7, 54, 35], ⟨236, true, (99969/1000000)⟩⟩, ⟨.polynomial 41, [5, 48, 33, 3, 37], ⟨47, true, (54579/500000)⟩⟩]
def state56 : List Endpoint := [⟨47, true, (54579/500000)⟩, ⟨236, true, (99969/1000000)⟩, ⟨36, true, (26851/250000)⟩, ⟨378, true, (287449/1000000)⟩, ⟨347, true, (168403/500000)⟩, ⟨234, true, (285963/1000000)⟩, ⟨34, true, (14659/40000)⟩, ⟨167, true, (63241/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨47, true, (54579/500000)⟩, ⟨236, true, (99969/1000000)⟩, ⟨36, true, (26851/250000)⟩, ⟨378, true, (287449/1000000)⟩, ⟨347, true, (168403/500000)⟩, ⟨234, true, (285963/1000000)⟩, ⟨167, true, (63241/500000)⟩, ⟨237, true, (70443/250000)⟩, ⟨467, true, (75403/500000)⟩, ⟨123, true, (7149/25000)⟩, ⟨28, true, (2233/6250)⟩, ⟨37, true, (60871/250000)⟩, ⟨378, false, (239573/500000)⟩, ⟨478, true, (26297/200000)⟩, ⟨347, false, (264077/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨38, false, (565730616171/1000000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (531077/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 7, 9, 13, 15, 20, 23, 32, 36, 37, 38, 42, 45, 46, 49, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 14, [24, 11, 29, 7, 10, 21, 12], ⟨26, true, (5353/31250)⟩⟩, ⟨.polynomial 72, [6, 7, 28, 22, 10, 9, 16], ⟨267, true, (178479/1000000)⟩⟩, ⟨.polynomial 23, [1, 31, 26], ⟨28, true, (22331/62500)⟩⟩, ⟨.polynomial 63, [4, 29, 26], ⟨234, true, (285969/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [20, 24, 33, 6, 4, 8, 17], ⟨467, true, (150819/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [19, 0, 26, 28, 1, 12], ⟨236, true, (9997/100000)⟩⟩]
def state57 : List Endpoint := [⟨236, true, (9997/100000)⟩, ⟨467, true, (150819/1000000)⟩, ⟨234, true, (285969/1000000)⟩, ⟨28, true, (22331/62500)⟩, ⟨267, true, (178479/1000000)⟩, ⟨26, true, (5353/31250)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-22331/62500),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-279/1000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-9997/100000),[])]
def factor8 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-168403/500000),[])]
def factor11 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-178479/1000000),[])]
def factor12 : Polynomial := [(1,[6, 9]), (-1,[2, 9]), (-1,[7, 8]), (1,[2, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5]),(-1,[3])]
def factor18 : Polynomial := [(1,[2]),(-1,[4])]
def factor19 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]),(-1,[3])]
def factor27 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation28
def factor28 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (3,4,5,7) [6] false
end CoordinateRelation29
def factor29 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[2, 3]), (1,[4, 9]), (-1,[2, 9]), (-1,[8])]
namespace CoordinateRelation30
def rel : Relation := Relation.quad (3,4,5,9) [6, 7] false
end CoordinateRelation30
def factor30 : Polynomial := [((32/125),[]), (-1,[3, 4]), (1,[2, 3]), (1,[4, 13]), (-1,[2, 13]), (-1,[12])]
namespace CoordinateRelation31
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation31
def factor31 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor32 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-287449/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state57, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (22331/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((22331/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨248, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (9997/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((9997/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (168403/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((168403/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (178479/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((178479/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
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
  · have he := hb (⟨268, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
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
  · have he := p.projected_budgets.2.t3
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation28.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation28.rel.index facts true).getD [] = (CoordinateRelation28.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.rel.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,4,5,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation29.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation29.rel.index facts true).getD [] = (CoordinateRelation29.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.rel.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,4,5,9) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation30.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation30.rel.index facts true).getD [] = (CoordinateRelation30.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.rel.terms) hs (by decide +kernel) hr
    unfold factor30
    norm_num [CoordinateRelation30.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation31.terms (by simpa [CoordinateRelation31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation31.terms) hs (by decide +kernel) hr
    unfold factor31
    norm_num [CoordinateRelation31.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨378, true, (287449/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((287449/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((185177/1000000),(575261/1000000)), ((134917/1000000),(234367/500000)), ((134089/250000),(87583/100000)), ((537041/1000000),(437243/500000)), ((536821/1000000),(87583/100000)), ((537041/1000000),(437243/500000)), ((487947/1000000),(41963/50000)), ((39681/250000),(489807/1000000)), ((287849/1000000),(332777/500000)), ((629821/1000000),(437243/500000)), ((352709/500000),1), ((62757/500000),(552037/1000000)), ((134917/1000000),(413163/1000000)), ((142869/200000),1)]

def box0 : Box := [((90077/500000),(575529/1000000)), ((33407/250000),(470027/1000000)), ((529671/1000000),(876149/1000000)), ((531077/1000000),(54757/62500)), ((26549/50000),(876373/1000000)), ((531077/1000000),(874789/1000000)), ((88871/250000),(427251/500000)), ((12389/100000),(542863/1000000)), ((139113/500000),(670757/1000000)), ((124583/200000),(220/251)), ((703039/1000000),1), ((125211/1000000),(3463/6250)), ((33407/250000),(418577/1000000)), ((703253/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(90077/500000)⟩, ⟨1,1,true,(33407/250000)⟩, ⟨2,12,true,(33407/250000)⟩, ⟨3,11,true,(125211/1000000)⟩, ⟨4,11,false,(3463/6250)⟩, ⟨5,2,false,(876149/1000000)⟩, ⟨5,10,true,(703039/1000000)⟩, ⟨6,5,false,(874789/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((90077/500000),(575529/1000000)), ((33407/250000),(470027/1000000)), ((529671/1000000),(876149/1000000)), ((531077/1000000),(54757/62500)), ((26549/50000),(876373/1000000)), ((531077/1000000),(874789/1000000)), ((459837/1000000),(42337/50000)), ((26927/200000),(542863/1000000)), ((139113/500000),(335101/500000)), ((624077/1000000),(874789/1000000)), ((703039/1000000),1), ((125211/1000000),(3463/6250)), ((33407/250000),(418577/1000000)), ((88587/125000),1)]
def cutGroup1 : List Cut := [⟨6,13,true,(88587/125000)⟩, ⟨7,7,true,(26927/200000)⟩, ⟨8,6,false,(42337/50000)⟩, ⟨9,9,false,(874789/1000000)⟩, ⟨10,8,false,(335101/500000)⟩, ⟨11,6,true,(359907/1000000)⟩, ⟨12,6,true,(459837/1000000)⟩, ⟨13,9,true,(624077/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((90077/500000),(575529/1000000)), ((33407/250000),(470027/1000000)), ((26549/50000),(35037/40000)), ((531077/1000000),(874789/1000000)), ((26549/50000),(876149/1000000)), ((531077/1000000),(874789/1000000)), ((459837/1000000),(42337/50000)), ((154489/1000000),(124557/250000)), ((11193/40000),(335101/500000)), ((624077/1000000),(874789/1000000)), ((703039/1000000),1), ((1957/15625),(3463/6250)), ((33407/250000),(418577/1000000)), ((88587/125000),1)]
def cutGroup2 : List Cut := [⟨14,8,true,(11193/40000)⟩, ⟨15,7,false,(124557/250000)⟩, ⟨16,7,true,(154489/1000000)⟩, ⟨17,3,false,(874789/1000000)⟩, ⟨18,2,true,(26549/50000)⟩, ⟨18,4,false,(876149/1000000)⟩, ⟨19,11,true,(1957/15625)⟩, ⟨20,2,false,(35037/40000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((90077/500000),(575307/1000000)), ((133897/1000000),(117231/250000)), ((26549/50000),(35037/40000)), ((531077/1000000),(437357/500000)), ((531077/1000000),(35037/40000)), ((531077/1000000),(437357/500000)), ((459837/1000000),(42337/50000)), ((154489/1000000),(124557/250000)), ((11193/40000),(335101/500000)), ((624077/1000000),(874789/1000000)), ((703039/1000000),1), ((1957/15625),(3463/6250)), ((133897/1000000),(418577/1000000)), ((88587/125000),1)]
def cutGroup3 : List Cut := [⟨21,4,false,(35037/40000)⟩, ⟨22,3,false,(437357/500000)⟩, ⟨23,5,false,(437357/500000)⟩, ⟨24,12,true,(133897/1000000)⟩, ⟨25,1,true,(133897/1000000)⟩, ⟨26,4,true,(531077/1000000)⟩, ⟨27,0,false,(575307/1000000)⟩, ⟨28,1,false,(117231/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((183541/1000000),(575307/1000000)), ((134553/1000000),(117231/250000)), ((26549/50000),(35037/40000)), ((134089/250000),(437357/500000)), ((531077/1000000),(35037/40000)), ((134089/250000),(437357/500000)), ((459837/1000000),(42337/50000)), ((154489/1000000),(124557/250000)), ((11193/40000),(667741/1000000)), ((624077/1000000),(874789/1000000)), ((703039/1000000),1), ((125443/1000000),(3463/6250)), ((134553/1000000),(103983/250000)), ((88587/125000),1)]
def cutGroup4 : List Cut := [⟨28,3,true,(134089/250000)⟩, ⟨29,8,false,(667741/1000000)⟩, ⟨30,12,false,(103983/250000)⟩, ⟨31,5,true,(134089/250000)⟩, ⟨0,0,true,(183541/1000000)⟩, ⟨1,1,true,(134553/1000000)⟩, ⟨2,12,true,(134553/1000000)⟩, ⟨3,11,true,(125443/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((183541/1000000),(575307/1000000)), ((134553/1000000),(117231/250000)), ((26549/50000),(21897/25000)), ((134089/250000),(437357/500000)), ((531077/1000000),(35037/40000)), ((134089/250000),(874557/1000000)), ((119873/250000),(840257/1000000)), ((154489/1000000),(124557/250000)), ((11193/40000),(667741/1000000)), ((624077/1000000),(874557/1000000)), ((352281/500000),1), ((125443/1000000),(276169/500000)), ((134553/1000000),(103983/250000)), ((571/800),1)]
def cutGroup5 : List Cut := [⟨4,11,false,(276169/500000)⟩, ⟨5,2,false,(21897/25000)⟩, ⟨5,10,true,(352281/500000)⟩, ⟨6,5,false,(874557/1000000)⟩, ⟨6,13,true,(571/800)⟩, ⟨8,6,false,(840257/1000000)⟩, ⟨9,9,false,(874557/1000000)⟩, ⟨12,6,true,(119873/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((183541/1000000),(575307/1000000)), ((134553/1000000),(117231/250000)), ((531077/1000000),(437927/500000)), ((134089/250000),(874557/1000000)), ((531077/1000000),(21897/25000)), ((134089/250000),(874557/1000000)), ((119873/250000),(840257/1000000)), ((9841/62500),(49137/100000)), ((286569/1000000),(667741/1000000)), ((157339/250000),(874557/1000000)), ((352281/500000),1), ((125443/1000000),(276169/500000)), ((134553/1000000),(103983/250000)), ((571/800),1)]
def cutGroup6 : List Cut := [⟨13,9,true,(157339/250000)⟩, ⟨14,8,true,(286569/1000000)⟩, ⟨15,7,false,(49137/100000)⟩, ⟨16,7,true,(9841/62500)⟩, ⟨17,3,false,(874557/1000000)⟩, ⟨18,2,true,(531077/1000000)⟩, ⟨18,4,false,(21897/25000)⟩, ⟨20,2,false,(437927/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((183541/1000000),(71909/125000)), ((67293/500000),(468783/1000000)), ((531077/1000000),(437927/500000)), ((134089/250000),(174909/200000)), ((134089/250000),(437927/500000)), ((134089/250000),(174909/200000)), ((119873/250000),(840257/1000000)), ((9841/62500),(49137/100000)), ((286569/1000000),(667741/1000000)), ((157339/250000),(874557/1000000)), ((352281/500000),1), ((125443/1000000),(276169/500000)), ((67293/500000),(103983/250000)), ((571/800),1)]
def cutGroup7 : List Cut := [⟨21,4,false,(437927/500000)⟩, ⟨22,3,false,(174909/200000)⟩, ⟨23,5,false,(174909/200000)⟩, ⟨24,12,true,(67293/500000)⟩, ⟨25,1,true,(67293/500000)⟩, ⟨26,4,true,(134089/250000)⟩, ⟨27,0,false,(71909/125000)⟩, ⟨28,1,false,(468783/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((185177/1000000),(71909/125000)), ((67453/500000),(468783/1000000)), ((531077/1000000),(437927/500000)), ((536821/1000000),(174909/200000)), ((134089/250000),(437927/500000)), ((536821/1000000),(174909/200000)), ((119873/250000),(840257/1000000)), ((9841/62500),(49137/100000)), ((286569/1000000),(166861/250000)), ((157339/250000),(874557/1000000)), ((352281/500000),1), ((62757/500000),(276169/500000)), ((67453/500000),(207847/500000)), ((571/800),1)]
def cutGroup8 : List Cut := [⟨28,3,true,(536821/1000000)⟩, ⟨29,8,false,(166861/250000)⟩, ⟨30,12,false,(207847/500000)⟩, ⟨31,5,true,(536821/1000000)⟩, ⟨0,0,true,(185177/1000000)⟩, ⟨1,1,true,(67453/500000)⟩, ⟨2,12,true,(67453/500000)⟩, ⟨3,11,true,(62757/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((185177/1000000),(71909/125000)), ((67453/500000),(468783/1000000)), ((531077/1000000),(2737/3125)), ((536821/1000000),(174909/200000)), ((134089/250000),(437927/500000)), ((536821/1000000),(437243/500000)), ((119873/250000),(41963/50000)), ((9841/62500),(49137/100000)), ((286569/1000000),(166861/250000)), ((157339/250000),(437243/500000)), ((352709/500000),1), ((62757/500000),(552037/1000000)), ((67453/500000),(207847/500000)), ((142869/200000),1)]
def cutGroup9 : List Cut := [⟨4,11,false,(552037/1000000)⟩, ⟨5,2,false,(2737/3125)⟩, ⟨5,10,true,(704717/1000000)⟩, ⟨6,5,false,(437243/500000)⟩, ⟨6,13,true,(142869/200000)⟩, ⟨8,6,false,(41963/50000)⟩, ⟨32,10,true,(352709/500000)⟩, ⟨9,9,false,(437243/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((185177/1000000),(71909/125000)), ((67453/500000),(468783/1000000)), ((134089/250000),(2737/3125)), ((536821/1000000),(437243/500000)), ((134089/250000),(2737/3125)), ((536821/1000000),(437243/500000)), ((487947/1000000),(41963/50000)), ((39681/250000),(489807/1000000)), ((287849/1000000),(166861/250000)), ((629821/1000000),(437243/500000)), ((352709/500000),1), ((62757/500000),(552037/1000000)), ((67453/500000),(207847/500000)), ((142869/200000),1)]
def cutGroup10 : List Cut := [⟨12,6,true,(487947/1000000)⟩, ⟨13,9,true,(629821/1000000)⟩, ⟨14,8,true,(287849/1000000)⟩, ⟨15,7,false,(489807/1000000)⟩, ⟨16,7,true,(39681/250000)⟩, ⟨17,3,false,(437243/500000)⟩, ⟨18,2,true,(134089/250000)⟩, ⟨18,4,false,(2737/3125)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((185177/1000000),(575261/1000000)), ((134917/1000000),(234367/500000)), ((134089/250000),(87583/100000)), ((537041/1000000),(437243/500000)), ((536821/1000000),(87583/100000)), ((536821/1000000),(437243/500000)), ((487947/1000000),(41963/50000)), ((39681/250000),(489807/1000000)), ((287849/1000000),(166861/250000)), ((629821/1000000),(437243/500000)), ((352709/500000),1), ((62757/500000),(552037/1000000)), ((134917/1000000),(207847/500000)), ((142869/200000),1)]
def cutGroup11 : List Cut := [⟨20,2,false,(87583/100000)⟩, ⟨21,4,false,(87583/100000)⟩, ⟨24,12,true,(134917/1000000)⟩, ⟨25,1,true,(134917/1000000)⟩, ⟨26,4,true,(536821/1000000)⟩, ⟨27,0,false,(575261/1000000)⟩, ⟨28,1,false,(234367/500000)⟩, ⟨28,3,true,(537041/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨29,8,false,(332777/500000)⟩, ⟨30,12,false,(413163/1000000)⟩, ⟨31,5,true,(537041/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state57, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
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
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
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
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  exact coordinate_bounds p hbox hs hstate57


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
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

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.BoundsRpmmmpmpm
