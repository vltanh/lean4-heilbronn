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

/-! The scalar contradiction of the CR/FS route Rpmmmpmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmmpmpp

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

def facts : List SFact := [Bracket.fact (8,9,7) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,9,0) true, Bracket.fact (5,6,2) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (7,2,4) true, Bracket.fact (7,2,9) false, Bracket.fact (3,7,5) false, Bracket.fact (6,2,1) false, Bracket.fact (6,2,9) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (6,0,4) false, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) true] ++ base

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
  let tb18 := (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,2,4) true) :: (Bracket.fact (7,2,9) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .hull 5, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 6, false, false⟩, ⟨4, .central false, .hull 2, .hull 5, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩]) ht10 (by rfl)
  let tb19 := (Bracket.fact (7,8,1) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht18 (by rfl)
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

def seeds : List Endpoint := [⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (332981149811/605000000000)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (30222731/157502500)⟩, ⟨124, true, (23343/55000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (3,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2908323117/3465055000))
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
    cap_seed hs (2,1,9) false (332981149811/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((332981149811/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,8) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (30222731/157502500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-30222731/157502500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (-1,[124, 347]), (1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.six 0 4 2 3 6 8
def clause : Clause := [[(-1,[236, 48]), (-1,[368, 24]), (-1,[268, 34]), (1,[238, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 2 3 4 5 1 7
def clause : Clause := [[(1,[145, 237]), (-1,[157, 234]), (-1,[147, 235]), (-1,[457, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (-1,[357, 14]), (-1,[57, 134]), (1,[37, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 4 1 2 3 7 8
def clause : Clause := [[(-1,[237, 148]), (-1,[378, 124]), (1,[278, 134]), (-1,[238, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 4 1 2 3 8 9
def clause : Clause := [[(-1,[238, 149]), (-1,[389, 124]), (1,[289, 134]), (-1,[239, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 4 7 2 3 6 8
def clause : Clause := [[(-1,[236, 478]), (-1,[368, 247]), (-1,[268, 347]), (1,[238, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 4 9 2 3 6 8
def clause : Clause := [[(-1,[236, 489]), (-1,[368, 249]), (-1,[268, 349]), (1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 5 7 0 2 3 8
def clause : Clause := [[(-1,[23, 578]), (-1,[238, 57]), (-1,[38, 257]), (1,[28, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (1,[235, 68]), (-1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 6 8 2 3 4 1
def clause : Clause := [[(1,[234, 168]), (-1,[134, 268]), (-1,[124, 368]), (-1,[123, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(-1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.supportPent (2,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := earSupportTerms (2,3,4,9,1) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨3,2,6,7,8⟩
def clause : Clause := [[(1,[236, 378]), (-1,[237, 368]), (-1,[238, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨4,2,3,1,9⟩
def clause : Clause := [[(-1,[234, 149]), (-1,[124, 349]), (1,[249, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(1,[37, 457]), (-1,[47, 357]), (-1,[57, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(-1,[347, 157]), (-1,[357, 147]), (1,[137, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 3 4 5 1 6 8
def clause : Clause := [[(-1,[156, 348]), (-1,[168, 345]), (1,[568, 134]), (-1,[158, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 3 6 2 4 1 7
def clause : Clause := [[(-1,[124, 367]), (-1,[147, 236]), (-1,[127, 346]), (1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 7 2 4 6 8
def clause : Clause := [[(1,[246, 378]), (-1,[468, 237]), (-1,[268, 347]), (-1,[248, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 6 8 2 3 4 7
def clause : Clause := [[(1,[234, 678]), (-1,[347, 268]), (-1,[247, 368]), (-1,[237, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 6 8 2 3 4 9
def clause : Clause := [[(1,[234, 689]), (-1,[349, 268]), (-1,[249, 368]), (-1,[239, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 6 8 2 3 5 1
def clause : Clause := [[(1,[235, 168]), (-1,[135, 268]), (-1,[125, 368]), (-1,[123, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 8 9 2 3 4 1
def clause : Clause := [[(-1,[234, 189]), (1,[134, 289]), (-1,[124, 389]), (-1,[123, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [[(1,[23]), (1,[13]), (-1,[12]), (-1,[123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,3,6,8)
def clause : Clause := [[(-1,[236]), (-1,[268]), (1,[238]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (3,6,7,8)
def clause : Clause := [[(-1,[367]), (1,[378]), (-1,[368]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.quad (3,4,5,9) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.quad (4,5,9,1) [7] false
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.quad (4,5,9,8) [7] false
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.supportPent (4,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def terms : SignedPoly := earSupportTerms (0,2,3,4,5) true (1399489/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C69

namespace C70
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,3,8) 6
def clause : Clause := [[(1,[238]), (-1,[236]), (-1,[368]), (-1,[268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨4,0,3,8,9⟩
def clause : Clause := [[(-1,[34, 489]), (1,[48, 349]), (-1,[49, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨4,3,1,8,9⟩
def clause : Clause := [[(-1,[134, 489]), (-1,[348, 149]), (1,[349, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨1,3,4,8,9⟩
def clause : Clause := [[(1,[134, 189]), (-1,[138, 149]), (-1,[139, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 3 4 1 7 8 9
def clause : Clause := [[(1,[178, 349]), (-1,[789, 134]), (-1,[189, 347]), (-1,[179, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 4 6 2 3 5 1
def clause : Clause := [[(1,[235, 146]), (-1,[135, 246]), (-1,[125, 346]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (1,[135, 279]), (-1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.supportPent (3,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (1,[36, 347]), (-1,[37, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (-1,[14, 347]), (1,[47, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (1,[47, 137]), (-1,[17, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨2,0,3,4,5⟩
def clause : Clause := [[(-1,[23, 245]), (1,[24, 235]), (-1,[25, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨3,4,6,7,9⟩
def clause : Clause := [[(-1,[346, 379]), (1,[347, 369]), (-1,[349, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C100

namespace C101
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 3 1 0 4 8 9
def clause : Clause := [[(-1,[48, 139]), (-1,[489, 13]), (1,[89, 134]), (-1,[49, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨4,2,5,1,6⟩
def clause : Clause := [[(1,[245, 146]), (-1,[124, 456]), (-1,[246, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨8,0,3,4,9⟩
def clause : Clause := [[(-1,[38, 489]), (1,[48, 389]), (-1,[89, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨3,2,4,6,7⟩
def clause : Clause := [[(-1,[234, 367]), (1,[236, 347]), (-1,[237, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 7 8 3 4 1 9
def clause : Clause := [[(-1,[134, 789]), (-1,[149, 378]), (-1,[139, 478]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨6,4,5,1,8⟩
def clause : Clause := [[(-1,[456, 168]), (1,[146, 568]), (-1,[468, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmp.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C28.terms (by simpa [C28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C29.terms (by
      have h := p.upper_area.1
      norm_num [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C30.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C30.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C31.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C31.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C32.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C33.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 2 3 4 9 1 true (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,9) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (3,4,5,9) [6, 7] true (by decide +kernel),
    quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel),
    quad_cost_clause p.domain hs (4,5,9,8) [7] false (by decide +kernel),
    support_pent_clause p.domain hs (4,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 2 3 4 5 true (38/125) (66/125) (351/1000) (1399489/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (0,2,3) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,3,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,5) true (351/1000) (31/251) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]))) (by decide +kernel),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    signed_clause hs C100.terms (by
      have h := p.upper_area.2
      norm_num [C100.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [81, 62, 78, 66, 25], ⟨123, true, (11851/125000)⟩⟩, ⟨.polynomial 1, [82, 50, 77, 65, 22], ⟨235, true, (220753/1000000)⟩⟩, ⟨.polynomial 2, [68, 40, 64, 56, 12], ⟨247, true, (164701/1000000)⟩⟩, ⟨.polynomial 3, [59, 42, 56, 44, 14], ⟨148, true, (22731/200000)⟩⟩, ⟨.polynomial 4, [69, 74, 49, 84, 62, 81, 20], ⟨46, true, (1143/10000)⟩⟩, ⟨.polynomial 5, [67, 73, 43, 84, 2, 74, 25], ⟨127, true, (117007/1000000)⟩⟩, ⟨.polynomial 6, [62, 74, 44, 82, 60, 75, 26], ⟨137, true, (38003/250000)⟩⟩, ⟨.polynomial 7, [40, 73, 45, 5, 47, 6, 9], ⟨237, true, (48033/500000)⟩⟩]
def state0 : List Endpoint := [⟨237, true, (48033/500000)⟩, ⟨137, true, (38003/250000)⟩, ⟨127, true, (117007/1000000)⟩, ⟨46, true, (1143/10000)⟩, ⟨148, true, (22731/200000)⟩, ⟨247, true, (164701/1000000)⟩, ⟨235, true, (220753/1000000)⟩, ⟨123, true, (11851/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [87, 46, 68, 80, 76, 70, 10], ⟨27, true, (128681/1000000)⟩⟩, ⟨.polynomial 9, [85, 47, 59, 81, 77, 65, 11], ⟨37, true, (152177/1000000)⟩⟩, ⟨.polynomial 10, [2, 6, 53, 72, 74, 48, 20], ⟨278, true, (88579/500000)⟩⟩, ⟨.polynomial 11, [75, 48, 53, 73, 74, 7, 21], ⟨289, true, (4419/25000)⟩⟩, ⟨.polynomial 12, [77, 47, 57, 9, 70, 66, 28], ⟨467, true, (28791/250000)⟩⟩, ⟨.polynomial 13, [78, 47, 58, 74, 71, 65, 29], ⟨469, true, (60499/500000)⟩⟩, ⟨.polynomial 14, [57, 46, 40, 65, 56, 47, 15], ⟨379, true, (54427/500000)⟩⟩, ⟨.polynomial 15, [96, 45, 79, 83, 89, 75, 38], ⟨357, true, (21037/200000)⟩⟩]
def state1 : List Endpoint := [⟨357, true, (21037/200000)⟩, ⟨379, true, (54427/500000)⟩, ⟨469, true, (60499/500000)⟩, ⟨467, true, (28791/250000)⟩, ⟨289, true, (4419/25000)⟩, ⟨278, true, (88579/500000)⟩, ⟨37, true, (152177/1000000)⟩, ⟨27, true, (128681/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [97, 47, 92, 74, 95, 61, 33], ⟨68, true, (98363/1000000)⟩⟩, ⟨.polynomial 17, [73, 75, 79, 62, 16, 53, 35], ⟨168, true, (13297/100000)⟩⟩, ⟨.polynomial 18, [75, 0, 59, 63, 69, 54, 28], ⟨568, true, (23343/250000)⟩⟩, ⟨.polynomial 19, [70, 45, 51, 62, 66, 49, 25], ⟨178, true, (98363/1000000)⟩⟩, ⟨.polynomial 20, [11, 88, 80], ⟨25, true, (314681/1000000)⟩⟩, ⟨.polynomial 21, [96, 16, 76], ⟨34, true, (3003/10000)⟩⟩, ⟨.polynomial 22, [97, 5, 67], ⟨38, true, (284363/1000000)⟩⟩, ⟨.polynomial 23, [83, 17, 56], ⟨125, true, (303007/1000000)⟩⟩]
def state2 : List Endpoint := [⟨125, true, (303007/1000000)⟩, ⟨38, true, (284363/1000000)⟩, ⟨34, true, (3003/10000)⟩, ⟨25, true, (314681/1000000)⟩, ⟨178, true, (98363/1000000)⟩, ⟨568, true, (23343/250000)⟩, ⟨168, true, (13297/100000)⟩, ⟨68, true, (98363/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [79, 70, 11], ⟨347, true, (75291/250000)⟩⟩, ⟨.polynomial 25, [80, 69, 11], ⟨349, true, (153499/500000)⟩⟩, ⟨.polynomial 26, [59, 56, 6], ⟨158, true, (284363/1000000)⟩⟩, ⟨.polynomial 27, [89, 39], ⟨249, true, (196077/1000000)⟩⟩, ⟨.polynomial 28, [94], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 29, [70], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 30, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 31, [], ⟨458, false, (249/1000)⟩⟩]
def state3 : List Endpoint := [⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨249, true, (196077/1000000)⟩, ⟨158, true, (284363/1000000)⟩, ⟨349, true, (153499/500000)⟩, ⟨347, true, (75291/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [], ⟨459, false, (249/1000)⟩⟩, ⟨.polynomial 33, [], ⟨159, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,4, true⟩, [56, 18, 102, 24, 59, 100, 49], ⟨247, false, (117437/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [57, 19, 103, 25, 56, 42], ⟨378, false, (51451/100000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [52, 81, 94, 101, 116, 14, 106], ⟨46, true, (76001/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [53, 82, 95, 102, 99, 93, 33], ⟨146, true, (247021/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [54, 83, 96, 103, 35, 13, 73], ⟨467, true, (153053/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [55, 84, 97, 104, 11, 13, 73], ⟨469, true, (161037/1000000)⟩⟩]
def state4 : List Endpoint := [⟨469, true, (161037/1000000)⟩, ⟨467, true, (153053/1000000)⟩, ⟨146, true, (247021/1000000)⟩, ⟨46, true, (76001/500000)⟩, ⟨378, false, (51451/100000)⟩, ⟨247, false, (117437/200000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 5,1, false⟩, [56, 85, 98, 105, 16, 91, 13], ⟨156, true, (19901/62500)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [57, 86, 99, 106, 101, 25, 71], ⟨567, true, (47807/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [58, 87, 100, 107, 36, 35, 22], ⟨167, true, (911/8000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,8, true⟩, [59, 88, 101, 108, 32, 86], ⟨678, true, (48941/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 8,9, false⟩, [60, 89, 102, 109, 32, 86], ⟨689, true, (24449/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, true⟩, [15, 7, 93, 100, 53, 47], ⟨156, false, (45289/62500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [52, 75, 31, 30, 17, 22, 105], ⟨127, true, (146331/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 1,8, false⟩, [11, 3, 92, 93, 52, 27], ⟨168, false, (21139/50000)⟩⟩]
def state5 : List Endpoint := [⟨168, false, (21139/50000)⟩, ⟨127, true, (146331/1000000)⟩, ⟨156, false, (45289/62500)⟩, ⟨689, true, (24449/250000)⟩, ⟨678, true, (48941/500000)⟩, ⟨167, true, (911/8000)⟩, ⟨567, true, (47807/500000)⟩, ⟨156, true, (19901/62500)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨168, false, (21139/50000)⟩, ⟨127, true, (146331/1000000)⟩, ⟨156, false, (45289/62500)⟩, ⟨689, true, (24449/250000)⟩, ⟨167, true, (911/8000)⟩, ⟨567, true, (47807/500000)⟩, ⟨156, true, (19901/62500)⟩, ⟨469, true, (161037/1000000)⟩, ⟨467, true, (153053/1000000)⟩, ⟨146, true, (247021/1000000)⟩, ⟨46, true, (76001/500000)⟩, ⟨378, false, (51451/100000)⟩, ⟨247, false, (117437/200000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨158, true, (284363/1000000)⟩, ⟨38, true, (284363/1000000)⟩, ⟨25, true, (314681/1000000)⟩, ⟨178, true, (98363/1000000)⟩, ⟨568, true, (23343/250000)⟩, ⟨168, true, (13297/100000)⟩, ⟨357, true, (21037/200000)⟩, ⟨148, true, (22731/200000)⟩, ⟨235, true, (220753/1000000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (332981149811/605000000000)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 25, 27, 28, 29, 30, 32, 44, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 84, 85, 86, 87, 88, 89, 92, 93, 94, 95, 96, 99, 101, 103, 105, 106, 107, 108, 110, 112, 114, 115, 116, 117, 119, 121, 123, 124, 126, 128, 129] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [30, 58, 62, 64, 89, 21, 88], ⟨27, true, (17469/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [31, 59, 63, 65, 81, 28, 19], ⟨237, true, (9583/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [32, 60, 64, 66, 39, 19], ⟨347, false, (36313/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,9, true⟩, [33, 61, 65, 67, 17, 16], ⟨579, false, (3262/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [34, 62, 66, 68, 64, 27, 28], ⟨678, true, (49759/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [7, 9, 10, 63, 68, 31, 65], ⟨478, true, (3829/40000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 4,5, true⟩, [34, 58, 61, 62, 21, 20], ⟨457, false, (216291/1000000)⟩⟩, ⟨.polynomial 34, [25, 45], ⟨239, true, (97989/500000)⟩⟩]
def state6 : List Endpoint := [⟨239, true, (97989/500000)⟩, ⟨457, false, (216291/1000000)⟩, ⟨478, true, (3829/40000)⟩, ⟨678, true, (49759/500000)⟩, ⟨579, false, (3262/15625)⟩, ⟨347, false, (36313/62500)⟩, ⟨237, true, (9583/40000)⟩, ⟨27, true, (17469/125000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 35, [7, 90, 85], ⟨25, true, (40719/125000)⟩⟩, ⟨.polynomial 36, [95, 19, 82], ⟨34, true, (169001/500000)⟩⟩, ⟨.polynomial 37, [87, 11, 68], ⟨125, true, (332331/1000000)⟩⟩, ⟨.polynomial 38, [84, 81, 20], ⟨134, true, (433021/1000000)⟩⟩, ⟨.polynomial 39, [85, 80, 20], ⟨347, true, (339053/1000000)⟩⟩, ⟨.polynomial 40, [86, 79, 20], ⟨349, true, (347037/1000000)⟩⟩, ⟨.polynomial 41, [82, 81, 9], ⟨378, true, (142759/500000)⟩⟩, ⟨.polynomial 42, [82, 81, 18], ⟨389, true, (70949/250000)⟩⟩]
def state7 : List Endpoint := [⟨389, true, (70949/250000)⟩, ⟨378, true, (142759/500000)⟩, ⟨349, true, (347037/1000000)⟩, ⟨347, true, (339053/1000000)⟩, ⟨134, true, (433021/1000000)⟩, ⟨125, true, (332331/1000000)⟩, ⟨34, true, (169001/500000)⟩, ⟨25, true, (40719/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 43, [14, 83, 95, 84, 27], ⟨236, true, (46867/500000)⟩⟩, ⟨.polynomial 44, [7, 80, 102, 89, 54], ⟨48, true, (24923/250000)⟩⟩, ⟨.polynomial 2, [98, 80, 96, 5, 35], ⟨247, true, (235571/1000000)⟩⟩, ⟨.polynomial 45, [99, 45, 97, 91, 36], ⟨248, true, (24681/250000)⟩⟩, ⟨.polynomial 46, [100, 81, 98, 6, 37], ⟨249, true, (240271/1000000)⟩⟩, ⟨.polynomial 3, [9, 84, 93, 86, 58], ⟨148, true, (23009/200000)⟩⟩, ⟨.polynomial 47, [106, 99, 104, 3, 15], ⟨27, true, (141277/1000000)⟩⟩, ⟨.polynomial 48, [107, 48, 105, 10, 16], ⟨37, true, (191011/1000000)⟩⟩]
def state8 : List Endpoint := [⟨37, true, (191011/1000000)⟩, ⟨27, true, (141277/1000000)⟩, ⟨148, true, (23009/200000)⟩, ⟨249, true, (240271/1000000)⟩, ⟨248, true, (24681/250000)⟩, ⟨247, true, (235571/1000000)⟩, ⟨48, true, (24923/250000)⟩, ⟨236, true, (46867/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 49, [11, 82, 49, 86, 17], ⟨137, true, (191011/1000000)⟩⟩, ⟨.polynomial 50, [31, 97, 49, 99, 44, 98, 42], ⟨568, true, (6283/62500)⟩⟩, ⟨.polynomial 51, [104, 94, 88, 9, 27, 99, 38], ⟨136, true, (52621/500000)⟩⟩, ⟨.polynomial 52, [87, 25, 102, 14, 7, 95, 38], ⟨246, true, (61217/500000)⟩⟩, ⟨.polynomial 14, [13, 85, 80, 99, 12, 86, 57], ⟨379, true, (27527/250000)⟩⟩, ⟨.polynomial 15, [119, 85, 108, 111, 49, 106, 78], ⟨357, true, (26513/250000)⟩⟩, ⟨.polynomial 16, [120, 4, 117, 105, 21, 97, 73], ⟨68, true, (105067/1000000)⟩⟩, ⟨.polynomial 17, [19, 106, 109, 98, 49, 91, 75], ⟨168, true, (160137/1000000)⟩⟩]
def state9 : List Endpoint := [⟨168, true, (160137/1000000)⟩, ⟨68, true, (105067/1000000)⟩, ⟨357, true, (26513/250000)⟩, ⟨379, true, (27527/250000)⟩, ⟨246, true, (61217/500000)⟩, ⟨136, true, (52621/500000)⟩, ⟨568, true, (6283/62500)⟩, ⟨137, true, (191011/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [19, 107, 13, 99, 30, 92, 76], ⟨678, true, (114729/1000000)⟩⟩, ⟨.polynomial 54, [19, 108, 12, 100, 25, 93, 77], ⟨689, true, (110373/1000000)⟩⟩, ⟨.polynomial 55, [105, 109, 23, 101, 52, 8, 34], ⟨235, true, (58201/250000)⟩⟩, ⟨.polynomial 18, [109, 3, 100, 102, 106, 95, 52], ⟨568, true, (118163/1000000)⟩⟩, ⟨.polynomial 56, [116, 58, 114, 21, 54, 30, 53], ⟨278, true, (9727/40000)⟩⟩, ⟨.polynomial 57, [117, 90, 115, 21, 55, 96, 54], ⟨289, true, (29879/125000)⟩⟩, ⟨.polynomial 58, [54, 126, 56], ⟨13, true, (123/1000)⟩⟩, ⟨.polynomial 20, [16, 121, 116], ⟨25, true, (327277/1000000)⟩⟩]
def state10 : List Endpoint := [⟨25, true, (327277/1000000)⟩, ⟨13, true, (123/1000)⟩, ⟨289, true, (29879/125000)⟩, ⟨278, true, (9727/40000)⟩, ⟨568, true, (118163/1000000)⟩, ⟨235, true, (58201/250000)⟩, ⟨689, true, (110373/1000000)⟩, ⟨678, true, (114729/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨25, true, (327277/1000000)⟩, ⟨13, true, (123/1000)⟩, ⟨289, true, (29879/125000)⟩, ⟨278, true, (9727/40000)⟩, ⟨568, true, (118163/1000000)⟩, ⟨235, true, (58201/250000)⟩, ⟨689, true, (110373/1000000)⟩, ⟨678, true, (114729/1000000)⟩, ⟨168, true, (160137/1000000)⟩, ⟨68, true, (105067/1000000)⟩, ⟨357, true, (26513/250000)⟩, ⟨379, true, (27527/250000)⟩, ⟨246, true, (61217/500000)⟩, ⟨136, true, (52621/500000)⟩, ⟨137, true, (191011/1000000)⟩, ⟨37, true, (191011/1000000)⟩, ⟨148, true, (23009/200000)⟩, ⟨247, true, (235571/1000000)⟩, ⟨48, true, (24923/250000)⟩, ⟨236, true, (46867/500000)⟩, ⟨347, true, (339053/1000000)⟩, ⟨125, true, (332331/1000000)⟩, ⟨34, true, (169001/500000)⟩, ⟨457, false, (216291/1000000)⟩, ⟨478, true, (3829/40000)⟩, ⟨579, false, (3262/15625)⟩, ⟨347, false, (36313/62500)⟩, ⟨237, true, (9583/40000)⟩, ⟨127, true, (146331/1000000)⟩, ⟨146, true, (247021/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (332981149811/605000000000)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 21, 22, 23, 27, 29, 30, 33, 34, 36, 37, 38, 41, 49, 51, 53, 54, 56, 57, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 94, 95, 96, 97, 98, 100, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 59, [19, 12, 74], ⟨234, true, (19323/62500)⟩⟩, ⟨.polynomial 60, [20, 77, 70], ⟨238, true, (139867/500000)⟩⟩, ⟨.polynomial 61, [76, 15, 31], ⟨134, true, (445263/1000000)⟩⟩, ⟨.polynomial 62, [16, 72, 11], ⟨138, true, (358379/1000000)⟩⟩, ⟨.polynomial 63, [74, 73, 11], ⟨378, true, (300729/1000000)⟩⟩, ⟨.polynomial 64, [74, 73, 11], ⟨389, true, (296373/1000000)⟩⟩, ⟨.polynomial 65, [38], ⟨349, true, (99/200)⟩⟩, ⟨.polynomial 66, [39], ⟨149, true, (1/5)⟩⟩]
def state11 : List Endpoint := [⟨149, true, (1/5)⟩, ⟨349, true, (99/200)⟩, ⟨389, true, (296373/1000000)⟩, ⟨378, true, (300729/1000000)⟩, ⟨138, true, (358379/1000000)⟩, ⟨134, true, (445263/1000000)⟩, ⟨238, true, (139867/500000)⟩, ⟨234, true, (19323/62500)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 67, [40], ⟨489, true, (1/5)⟩⟩, ⟨.polynomial 68, [93, 41], ⟨49, true, (21109/100000)⟩⟩, ⟨.polynomial 28, [9], ⟨123, true, (19323/62500)⟩⟩, ⟨.polynomial 29, [8], ⟨145, false, (554737/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,4, true⟩, [66, 22, 93, 27, 68, 11, 59], ⟨247, false, (36499/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [66, 82, 22, 98, 97, 88, 78], ⟨456, true, (128621/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [66, 80, 95, 97, 94, 6, 75], ⟨179, true, (107421/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [63, 84, 91, 34, 103, 37, 33], ⟨46, true, (163913/1000000)⟩⟩]
def state12 : List Endpoint := [⟨46, true, (163913/1000000)⟩, ⟨179, true, (107421/1000000)⟩, ⟨456, true, (128621/1000000)⟩, ⟨247, false, (36499/62500)⟩, ⟨145, false, (554737/1000000)⟩, ⟨123, true, (19323/62500)⟩, ⟨49, true, (21109/100000)⟩, ⟨489, true, (1/5)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [64, 85, 92, 35, 95, 13, 32], ⟨146, true, (3942/15625)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [65, 86, 93, 36, 34, 37, 41], ⟨467, true, (88973/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [66, 87, 94, 37, 96, 28, 78], ⟨567, true, (479/5000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,8, true⟩, [67, 88, 95, 38, 22, 14], ⟨678, true, (11671/100000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 8,9, false⟩, [68, 89, 96, 39, 22, 14], ⟨689, true, (57443/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [47, 3, 91, 95, 10, 100, 49], ⟨126, true, (48143/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [48, 4, 92, 96, 15, 33], ⟨369, true, (96857/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [49, 5, 93, 97, 57, 87], ⟨146, false, (237649/500000)⟩⟩]
def state13 : List Endpoint := [⟨146, false, (237649/500000)⟩, ⟨369, true, (96857/1000000)⟩, ⟨126, true, (48143/200000)⟩, ⟨689, true, (57443/500000)⟩, ⟨678, true, (11671/100000)⟩, ⟨567, true, (479/5000)⟩, ⟨467, true, (88973/500000)⟩, ⟨146, true, (3942/15625)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 5,9, true⟩, [50, 6, 94, 98, 64, 56, 49], ⟨569, false, (117041/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [66, 87, 39, 35, 114, 25, 112], ⟨27, true, (28811/200000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 7,9, false⟩, [65, 34, 95, 39, 37, 11, 83], ⟨679, true, (49457/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,3, false⟩, [57, 7, 96, 97, 54, 25], ⟨236, true, (93867/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [16, 90, 92, 94, 50, 114, 29], ⟨37, true, (26197/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [17, 91, 93, 95, 28, 34, 18], ⟨237, true, (32301/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [18, 92, 94, 96, 73, 64], ⟨347, false, (143937/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,9, true⟩, [19, 93, 95, 97, 63, 62], ⟨579, false, (25907/125000)⟩⟩]
def state14 : List Endpoint := [⟨579, false, (25907/125000)⟩, ⟨347, false, (143937/250000)⟩, ⟨237, true, (32301/125000)⟩, ⟨37, true, (26197/125000)⟩, ⟨236, true, (93867/1000000)⟩, ⟨679, true, (49457/500000)⟩, ⟨27, true, (28811/200000)⟩, ⟨569, false, (117041/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨579, false, (25907/125000)⟩, ⟨347, false, (143937/250000)⟩, ⟨237, true, (32301/125000)⟩, ⟨37, true, (26197/125000)⟩, ⟨236, true, (93867/1000000)⟩, ⟨679, true, (49457/500000)⟩, ⟨27, true, (28811/200000)⟩, ⟨569, false, (117041/200000)⟩, ⟨146, false, (237649/500000)⟩, ⟨369, true, (96857/1000000)⟩, ⟨126, true, (48143/200000)⟩, ⟨689, true, (57443/500000)⟩, ⟨678, true, (11671/100000)⟩, ⟨567, true, (479/5000)⟩, ⟨467, true, (88973/500000)⟩, ⟨146, true, (3942/15625)⟩, ⟨46, true, (163913/1000000)⟩, ⟨179, true, (107421/1000000)⟩, ⟨456, true, (128621/1000000)⟩, ⟨247, false, (36499/62500)⟩, ⟨123, true, (19323/62500)⟩, ⟨49, true, (21109/100000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨349, true, (99/200)⟩, ⟨138, true, (358379/1000000)⟩, ⟨25, true, (327277/1000000)⟩, ⟨13, true, (123/1000)⟩, ⟨568, true, (118163/1000000)⟩, ⟨246, true, (61217/500000)⟩, ⟨136, true, (52621/500000)⟩, ⟨125, true, (332331/1000000)⟩, ⟨457, false, (216291/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (332981149811/605000000000)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 28, 32, 33, 36, 44, 45, 53, 55, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 121] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [7, 5, 61, 13, 31, 10, 78], ⟨127, true, (156927/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [8, 6, 62, 14, 68, 66, 23], ⟨478, true, (27629/250000)⟩⟩, ⟨.polynomial 69, [28, 56], ⟨24, true, (165917/1000000)⟩⟩, ⟨.polynomial 35, [9, 85, 82], ⟨25, true, (66011/200000)⟩⟩, ⟨.polynomial 36, [89, 20, 79], ⟨34, true, (349913/1000000)⟩⟩, ⟨.polynomial 70, [9, 34, 80], ⟨234, true, (309301/1000000)⟩⟩, ⟨.polynomial 71, [10, 83, 76], ⟨238, true, (279867/1000000)⟩⟩, ⟨.polynomial 37, [86, 6, 71], ⟨125, true, (342927/1000000)⟩⟩]
def state15 : List Endpoint := [⟨125, true, (342927/1000000)⟩, ⟨238, true, (279867/1000000)⟩, ⟨234, true, (309301/1000000)⟩, ⟨34, true, (349913/1000000)⟩, ⟨25, true, (66011/200000)⟩, ⟨24, true, (165917/1000000)⟩, ⟨478, true, (27629/250000)⟩, ⟨127, true, (156927/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 38, [83, 38, 23], ⟨134, true, (45053/100000)⟩⟩, ⟨.polynomial 39, [84, 80, 23], ⟨347, true, (181973/500000)⟩⟩, ⟨.polynomial 41, [81, 80, 22], ⟨378, true, (30271/100000)⟩⟩, ⟨.polynomial 42, [81, 20, 22], ⟨389, true, (304743/1000000)⟩⟩, ⟨.polynomial 72, [6, 84, 32, 36, 49], ⟨239, true, (126077/500000)⟩⟩, ⟨.polynomial 43, [15, 83, 6, 84, 46], ⟨236, true, (19459/200000)⟩⟩, ⟨.polynomial 73, [9, 36, 35, 88, 58], ⟨48, true, (6673/62500)⟩⟩, ⟨.polynomial 2, [9, 81, 95, 5, 52], ⟨247, true, (254133/1000000)⟩⟩]
def state16 : List Endpoint := [⟨247, true, (254133/1000000)⟩, ⟨48, true, (6673/62500)⟩, ⟨236, true, (19459/200000)⟩, ⟨239, true, (126077/500000)⟩, ⟨389, true, (304743/1000000)⟩, ⟨378, true, (30271/100000)⟩, ⟨347, true, (181973/500000)⟩, ⟨134, true, (45053/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 46, [10, 39, 96, 40, 53], ⟨249, true, (18859/50000)⟩⟩, ⟨.polynomial 74, [11, 39, 0, 91, 61], ⟨248, true, (57747/500000)⟩⟩, ⟨.polynomial 75, [9, 40, 92, 41, 62], ⟨148, true, (25903/200000)⟩⟩, ⟨.polynomial 76, [106, 42, 100, 99, 65], ⟨14, true, (10551/100000)⟩⟩, ⟨.polynomial 77, [40, 43, 98, 11, 68], ⟨139, true, (118349/1000000)⟩⟩, ⟨.polynomial 78, [46, 44, 0, 2, 58], ⟨189, true, (12067/100000)⟩⟩, ⟨.polynomial 47, [106, 101, 104, 6, 54], ⟨27, true, (74629/500000)⟩⟩, ⟨.polynomial 79, [82, 14, 1, 13, 40, 97, 67], ⟨178, true, (57073/500000)⟩⟩]
def state17 : List Endpoint := [⟨178, true, (57073/500000)⟩, ⟨27, true, (74629/500000)⟩, ⟨189, true, (12067/100000)⟩, ⟨139, true, (118349/1000000)⟩, ⟨14, true, (10551/100000)⟩, ⟨148, true, (25903/200000)⟩, ⟨248, true, (57747/500000)⟩, ⟨249, true, (18859/50000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 51, [104, 95, 90, 10, 23, 99, 43], ⟨136, true, (54037/500000)⟩⟩, ⟨.polynomial 52, [90, 27, 102, 15, 7, 96, 58], ⟨246, true, (133369/1000000)⟩⟩, ⟨.polynomial 80, [99, 0, 18, 101, 46, 44, 34], ⟨235, true, (53971/200000)⟩⟩, ⟨.polynomial 81, [113, 93, 110, 17, 54, 95, 70], ⟨47, true, (96699/1000000)⟩⟩, ⟨.polynomial 14, [17, 91, 87, 101, 16, 92, 67], ⟨379, true, (57167/500000)⟩⟩, ⟨.polynomial 82, [23, 93, 20, 108, 49, 97, 77], ⟨357, true, (4537/40000)⟩⟩, ⟨.polynomial 16, [118, 58, 116, 107, 26, 100, 81], ⟨68, true, (107777/1000000)⟩⟩, ⟨.polynomial 17, [22, 108, 111, 101, 51, 96, 83], ⟨168, true, (33371/200000)⟩⟩]
def state18 : List Endpoint := [⟨168, true, (33371/200000)⟩, ⟨68, true, (107777/1000000)⟩, ⟨357, true, (4537/40000)⟩, ⟨379, true, (57167/500000)⟩, ⟨47, true, (96699/1000000)⟩, ⟨235, true, (53971/200000)⟩, ⟨246, true, (133369/1000000)⟩, ⟨136, true, (54037/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 53, [22, 109, 16, 102, 34, 97, 84], ⟨678, true, (61753/500000)⟩⟩, ⟨.polynomial 54, [57, 110, 16, 103, 20, 98, 85], ⟨689, true, (158431/1000000)⟩⟩, ⟨.polynomial 18, [110, 2, 103, 104, 107, 99, 71], ⟨568, true, (59657/500000)⟩⟩, ⟨.polynomial 56, [29, 11, 115, 24, 55, 33, 72], ⟨278, true, (68637/250000)⟩⟩, ⟨.polynomial 83, [9, 53, 28, 7, 56, 97, 79], ⟨279, true, (110609/1000000)⟩⟩, ⟨.polynomial 57, [31, 15, 117, 25, 57, 59, 74], ⟨289, true, (158457/500000)⟩⟩, ⟨.polynomial 58, [74, 125, 58], ⟨13, true, (9573/62500)⟩⟩, ⟨.polynomial 20, [16, 121, 118], ⟨25, true, (167629/500000)⟩⟩]
def state19 : List Endpoint := [⟨25, true, (167629/500000)⟩, ⟨13, true, (9573/62500)⟩, ⟨289, true, (158457/500000)⟩, ⟨279, true, (110609/1000000)⟩, ⟨278, true, (68637/250000)⟩, ⟨568, true, (59657/500000)⟩, ⟨689, true, (158431/1000000)⟩, ⟨678, true, (61753/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨25, true, (167629/500000)⟩, ⟨13, true, (9573/62500)⟩, ⟨289, true, (158457/500000)⟩, ⟨279, true, (110609/1000000)⟩, ⟨278, true, (68637/250000)⟩, ⟨568, true, (59657/500000)⟩, ⟨689, true, (158431/1000000)⟩, ⟨678, true, (61753/500000)⟩, ⟨168, true, (33371/200000)⟩, ⟨68, true, (107777/1000000)⟩, ⟨357, true, (4537/40000)⟩, ⟨379, true, (57167/500000)⟩, ⟨47, true, (96699/1000000)⟩, ⟨235, true, (53971/200000)⟩, ⟨246, true, (133369/1000000)⟩, ⟨136, true, (54037/500000)⟩, ⟨27, true, (74629/500000)⟩, ⟨139, true, (118349/1000000)⟩, ⟨14, true, (10551/100000)⟩, ⟨148, true, (25903/200000)⟩, ⟨247, true, (254133/1000000)⟩, ⟨48, true, (6673/62500)⟩, ⟨236, true, (19459/200000)⟩, ⟨239, true, (126077/500000)⟩, ⟨347, true, (181973/500000)⟩, ⟨125, true, (342927/1000000)⟩, ⟨34, true, (349913/1000000)⟩, ⟨24, true, (165917/1000000)⟩, ⟨478, true, (27629/250000)⟩, ⟨127, true, (156927/1000000)⟩, ⟨579, false, (25907/125000)⟩, ⟨347, false, (143937/250000)⟩, ⟨237, true, (32301/125000)⟩, ⟨37, true, (26197/125000)⟩, ⟨146, true, (3942/15625)⟩, ⟨179, true, (107421/1000000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨349, true, (99/200)⟩, ⟨457, false, (216291/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 24, 25, 26, 27, 30, 32, 35, 37, 38, 39, 40, 41, 42, 43, 55, 57, 62, 63, 64, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127, 128] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 22, [89, 9, 76], ⟨38, true, (293777/1000000)⟩⟩, ⟨.polynomial 84, [13, 88, 75], ⟨45, true, (282699/1000000)⟩⟩, ⟨.polynomial 59, [24, 16, 82], ⟨234, true, (20229/62500)⟩⟩, ⟨.polynomial 60, [25, 85, 79], ⟨238, true, (56659/200000)⟩⟩, ⟨.polynomial 61, [84, 19, 38], ⟨134, true, (226681/500000)⟩⟩, ⟨.polynomial 62, [20, 81, 13], ⟨138, true, (367929/1000000)⟩⟩, ⟨.polynomial 63, [83, 82, 13], ⟨378, true, (154753/500000)⟩⟩, ⟨.polynomial 85, [30, 50], ⟨39, true, (190779/1000000)⟩⟩]
def state20 : List Endpoint := [⟨39, true, (190779/1000000)⟩, ⟨378, true, (154753/500000)⟩, ⟨138, true, (367929/1000000)⟩, ⟨134, true, (226681/500000)⟩, ⟨238, true, (56659/200000)⟩, ⟨234, true, (20229/62500)⟩, ⟨45, true, (282699/1000000)⟩, ⟨38, true, (293777/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 68, [6, 50], ⟨49, true, (213889/1000000)⟩⟩, ⟨.polynomial 28, [6], ⟨123, true, (20229/62500)⟩⟩, ⟨.polynomial 29, [5], ⟨145, false, (273319/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [74, 95, 98, 27, 12, 1, 61], ⟨137, false, (287977/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,4, true⟩, [74, 22, 99, 45, 76, 9, 67], ⟨247, false, (291223/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [74, 89, 22, 102, 11, 94, 86], ⟨456, true, (64681/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [70, 90, 96, 36, 41, 40, 35], ⟨46, true, (85817/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [71, 91, 97, 37, 100, 10, 34], ⟨146, true, (52457/200000)⟩⟩]
def state21 : List Endpoint := [⟨146, true, (52457/200000)⟩, ⟨46, true, (85817/500000)⟩, ⟨456, true, (64681/500000)⟩, ⟨247, false, (291223/500000)⟩, ⟨137, false, (287977/500000)⟩, ⟨145, false, (273319/500000)⟩, ⟨123, true, (20229/62500)⟩, ⟨49, true, (213889/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [72, 92, 98, 38, 36, 40, 44], ⟨467, true, (97857/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [73, 93, 99, 39, 101, 27, 85], ⟨567, true, (48691/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,8, true⟩, [74, 94, 100, 40, 22, 11], ⟨678, true, (5013/40000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,9, false⟩, [75, 95, 101, 41, 22, 30, 84], ⟨679, true, (25339/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [51, 3, 97, 100, 10, 105, 49], ⟨126, true, (256813/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [52, 4, 98, 101, 59, 32], ⟨369, true, (3937/40000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [53, 5, 99, 102, 66, 94], ⟨146, false, (473053/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, true⟩, [54, 6, 100, 103, 72, 65, 53], ⟨569, false, (145857/250000)⟩⟩]
def state22 : List Endpoint := [⟨569, false, (145857/250000)⟩, ⟨146, false, (473053/1000000)⟩, ⟨369, true, (3937/40000)⟩, ⟨126, true, (256813/1000000)⟩, ⟨679, true, (25339/250000)⟩, ⟨678, true, (5013/40000)⟩, ⟨567, true, (48691/500000)⟩, ⟨467, true, (97857/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [73, 91, 35, 34, 25, 112, 110], ⟨17, true, (100431/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,3, false⟩, [65, 6, 101, 102, 57, 21], ⟨236, true, (19583/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [15, 96, 98, 100, 23, 39, 16], ⟨237, true, (72041/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [16, 97, 99, 101, 79, 71], ⟨347, false, (143399/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,9, true⟩, [17, 98, 100, 102, 70, 69], ⟨579, false, (103319/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [5, 9, 96, 11, 54, 8, 112], ⟨127, true, (16253/100000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [6, 10, 97, 12, 103, 101, 66], ⟨478, true, (110859/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [76, 96, 98, 99, 121, 30, 23], ⟨37, true, (235001/1000000)⟩⟩]
def state23 : List Endpoint := [⟨37, true, (235001/1000000)⟩, ⟨478, true, (110859/1000000)⟩, ⟨127, true, (16253/100000)⟩, ⟨579, false, (103319/500000)⟩, ⟨347, false, (143399/250000)⟩, ⟨237, true, (72041/250000)⟩, ⟨236, true, (19583/200000)⟩, ⟨17, true, (100431/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨37, true, (235001/1000000)⟩, ⟨478, true, (110859/1000000)⟩, ⟨127, true, (16253/100000)⟩, ⟨579, false, (103319/500000)⟩, ⟨347, false, (143399/250000)⟩, ⟨237, true, (72041/250000)⟩, ⟨236, true, (19583/200000)⟩, ⟨17, true, (100431/1000000)⟩, ⟨146, false, (473053/1000000)⟩, ⟨369, true, (3937/40000)⟩, ⟨678, true, (5013/40000)⟩, ⟨467, true, (97857/500000)⟩, ⟨146, true, (52457/200000)⟩, ⟨46, true, (85817/500000)⟩, ⟨456, true, (64681/500000)⟩, ⟨247, false, (291223/500000)⟩, ⟨137, false, (287977/500000)⟩, ⟨123, true, (20229/62500)⟩, ⟨49, true, (213889/1000000)⟩, ⟨138, true, (367929/1000000)⟩, ⟨25, true, (167629/500000)⟩, ⟨13, true, (9573/62500)⟩, ⟨289, true, (158457/500000)⟩, ⟨568, true, (59657/500000)⟩, ⟨689, true, (158431/1000000)⟩, ⟨357, true, (4537/40000)⟩, ⟨246, true, (133369/1000000)⟩, ⟨136, true, (54037/500000)⟩, ⟨139, true, (118349/1000000)⟩, ⟨14, true, (10551/100000)⟩, ⟨179, true, (107421/1000000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨349, true, (99/200)⟩, ⟨457, false, (216291/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 13, 15, 16, 17, 18, 19, 20, 22, 23, 26, 32, 33, 34, 37, 38, 42, 46, 47, 49, 50, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 69, [20, 55], ⟨24, true, (169963/1000000)⟩⟩, ⟨.polynomial 36, [85, 14, 76], ⟨34, true, (178817/500000)⟩⟩, ⟨.polynomial 86, [2, 84, 27], ⟨35, true, (220713/500000)⟩⟩, ⟨.polynomial 70, [9, 29, 78], ⟨234, true, (81071/250000)⟩⟩, ⟨.polynomial 71, [10, 81, 75], ⟨238, true, (56783/200000)⟩⟩, ⟨.polynomial 37, [84, 7, 70], ⟨125, true, (34853/100000)⟩⟩, ⟨.polynomial 38, [81, 33, 18], ⟨134, true, (463359/1000000)⟩⟩, ⟨.polynomial 39, [82, 79, 18], ⟨347, true, (190857/500000)⟩⟩]
def state24 : List Endpoint := [⟨347, true, (190857/500000)⟩, ⟨134, true, (463359/1000000)⟩, ⟨125, true, (34853/100000)⟩, ⟨238, true, (56783/200000)⟩, ⟨234, true, (81071/250000)⟩, ⟨35, true, (220713/500000)⟩, ⟨34, true, (178817/500000)⟩, ⟨24, true, (169963/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 41, [80, 79, 18], ⟨378, true, (12453/40000)⟩⟩, ⟨.polynomial 42, [80, 18, 33], ⟨389, true, (10933/31250)⟩⟩, ⟨.polynomial 87, [8, 82, 10, 85, 14], ⟨36, true, (48043/500000)⟩⟩, ⟨.polynomial 72, [7, 39, 28, 44, 50], ⟨239, true, (3443/12500)⟩⟩, ⟨.polynomial 43, [17, 83, 7, 84, 47], ⟨236, true, (20681/200000)⟩⟩, ⟨.polynomial 88, [11, 80, 42, 5, 52], ⟨47, true, (101989/1000000)⟩⟩, ⟨.polynomial 73, [12, 45, 32, 88, 60], ⟨48, true, (54459/500000)⟩⟩, ⟨.polynomial 89, [11, 85, 95, 91, 54], ⟨245, true, (198187/1000000)⟩⟩]
def state25 : List Endpoint := [⟨245, true, (198187/1000000)⟩, ⟨48, true, (54459/500000)⟩, ⟨47, true, (101989/1000000)⟩, ⟨236, true, (20681/200000)⟩, ⟨239, true, (3443/12500)⟩, ⟨36, true, (48043/500000)⟩, ⟨389, true, (10933/31250)⟩, ⟨378, true, (12453/40000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 2, [12, 83, 96, 8, 55], ⟨247, true, (10661/40000)⟩⟩, ⟨.polynomial 46, [13, 49, 97, 50, 56], ⟨249, true, (47667/125000)⟩⟩, ⟨.polynomial 75, [11, 49, 92, 50, 64], ⟨148, true, (33143/250000)⟩⟩, ⟨.polynomial 90, [40, 51, 100, 12, 62], ⟨14, true, (106849/1000000)⟩⟩, ⟨.polynomial 77, [37, 52, 98, 13, 69], ⟨139, true, (61509/500000)⟩⟩, ⟨.polynomial 78, [40, 53, 0, 2, 60], ⟨189, true, (3117/25000)⟩⟩, ⟨.polynomial 47, [8, 101, 104, 5, 56], ⟨27, true, (39613/250000)⟩⟩, ⟨.polynomial 91, [23, 90, 30, 15, 39], ⟨47, true, (52253/500000)⟩⟩]
def state26 : List Endpoint := [⟨47, true, (52253/500000)⟩, ⟨27, true, (39613/250000)⟩, ⟨189, true, (3117/25000)⟩, ⟨139, true, (61509/500000)⟩, ⟨14, true, (106849/1000000)⟩, ⟨148, true, (33143/250000)⟩, ⟨249, true, (47667/125000)⟩, ⟨247, true, (10661/40000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 92, [19, 55, 46, 98, 66], ⟨248, true, (7813/62500)⟩⟩, ⟨.polynomial 51, [105, 97, 92, 12, 27, 100, 40], ⟨136, true, (110229/1000000)⟩⟩, ⟨.polynomial 52, [92, 31, 103, 18, 1, 98, 61], ⟨246, true, (143679/1000000)⟩⟩, ⟨.polynomial 80, [100, 0, 21, 102, 44, 41, 35], ⟨235, true, (17871/62500)⟩⟩, ⟨.polynomial 14, [19, 92, 88, 101, 18, 93, 69], ⟨379, true, (120287/1000000)⟩⟩, ⟨.polynomial 82, [25, 94, 22, 108, 46, 98, 78], ⟨357, true, (58957/500000)⟩⟩, ⟨.polynomial 16, [116, 53, 27, 107, 50, 101, 82], ⟨68, true, (55331/500000)⟩⟩, ⟨.polynomial 17, [24, 108, 111, 102, 48, 97, 84], ⟨168, true, (34141/200000)⟩⟩]
def state27 : List Endpoint := [⟨168, true, (34141/200000)⟩, ⟨68, true, (55331/500000)⟩, ⟨357, true, (58957/500000)⟩, ⟨379, true, (120287/1000000)⟩, ⟨235, true, (17871/62500)⟩, ⟨246, true, (143679/1000000)⟩, ⟨136, true, (110229/1000000)⟩, ⟨248, true, (7813/62500)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨168, true, (34141/200000)⟩, ⟨68, true, (55331/500000)⟩, ⟨357, true, (58957/500000)⟩, ⟨379, true, (120287/1000000)⟩, ⟨235, true, (17871/62500)⟩, ⟨246, true, (143679/1000000)⟩, ⟨136, true, (110229/1000000)⟩, ⟨47, true, (52253/500000)⟩, ⟨27, true, (39613/250000)⟩, ⟨189, true, (3117/25000)⟩, ⟨139, true, (61509/500000)⟩, ⟨14, true, (106849/1000000)⟩, ⟨148, true, (33143/250000)⟩, ⟨249, true, (47667/125000)⟩, ⟨247, true, (10661/40000)⟩, ⟨245, true, (198187/1000000)⟩, ⟨48, true, (54459/500000)⟩, ⟨236, true, (20681/200000)⟩, ⟨239, true, (3443/12500)⟩, ⟨36, true, (48043/500000)⟩, ⟨389, true, (10933/31250)⟩, ⟨347, true, (190857/500000)⟩, ⟨125, true, (34853/100000)⟩, ⟨234, true, (81071/250000)⟩, ⟨24, true, (169963/1000000)⟩, ⟨37, true, (235001/1000000)⟩, ⟨478, true, (110859/1000000)⟩, ⟨127, true, (16253/100000)⟩, ⟨579, false, (103319/500000)⟩, ⟨347, false, (143399/250000)⟩, ⟨237, true, (72041/250000)⟩, ⟨146, true, (52457/200000)⟩, ⟨46, true, (85817/500000)⟩, ⟨123, true, (20229/62500)⟩, ⟨179, true, (107421/1000000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨349, true, (99/200)⟩, ⟨457, false, (216291/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 26, 28, 31, 32, 33, 34, 35, 36, 37, 44, 45, 49, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 53, [21, 78, 14, 72, 30, 67, 55], ⟨678, true, (131949/1000000)⟩⟩, ⟨.polynomial 54, [38, 79, 14, 73, 19, 68, 56], ⟨689, true, (81149/500000)⟩⟩, ⟨.polynomial 18, [79, 2, 73, 74, 76, 69, 45], ⟨568, true, (119973/1000000)⟩⟩, ⟨.polynomial 83, [7, 37, 25, 6, 36, 66, 50], ⟨279, true, (3663/31250)⟩⟩, ⟨.polynomial 57, [27, 13, 85, 24, 37, 39, 47], ⟨289, true, (175901/500000)⟩⟩, ⟨.polynomial 58, [47, 90, 38], ⟨13, true, (10479/62500)⟩⟩, ⟨.polynomial 20, [14, 89, 86], ⟨25, true, (86113/250000)⟩⟩, ⟨.polynomial 21, [26, 39, 83], ⟨34, true, (4509/12500)⟩⟩]
def state28 : List Endpoint := [⟨34, true, (4509/12500)⟩, ⟨25, true, (86113/250000)⟩, ⟨13, true, (10479/62500)⟩, ⟨289, true, (175901/500000)⟩, ⟨279, true, (3663/31250)⟩, ⟨568, true, (119973/1000000)⟩, ⟨689, true, (81149/500000)⟩, ⟨678, true, (131949/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 93, [33, 91, 10], ⟨35, true, (89183/200000)⟩⟩, ⟨.polynomial 22, [28, 10, 81], ⟨38, true, (74937/250000)⟩⟩, ⟨.polynomial 84, [17, 93, 80], ⟨45, true, (145253/500000)⟩⟩, ⟨.polynomial 59, [28, 16, 87], ⟨234, true, (85021/250000)⟩⟩, ⟨.polynomial 60, [29, 90, 84], ⟨238, true, (57881/200000)⟩⟩, ⟨.polynomial 94, [93, 9, 76], ⟨259, true, (18951/62500)⟩⟩, ⟨.polynomial 61, [90, 20, 45], ⟨134, true, (232757/500000)⟩⟩, ⟨.polynomial 62, [21, 87, 15], ⟨138, true, (186967/500000)⟩⟩]
def state29 : List Endpoint := [⟨138, true, (186967/500000)⟩, ⟨134, true, (232757/500000)⟩, ⟨259, true, (18951/62500)⟩, ⟨238, true, (57881/200000)⟩, ⟨234, true, (85021/250000)⟩, ⟨45, true, (145253/500000)⟩, ⟨38, true, (74937/250000)⟩, ⟨35, true, (89183/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 63, [89, 88, 15], ⟨378, true, (317949/1000000)⟩⟩, ⟨.polynomial 85, [35, 59], ⟨39, true, (208397/1000000)⟩⟩, ⟨.polynomial 95, [4, 77], ⟨59, true, (987/10000)⟩⟩, ⟨.polynomial 68, [8, 60], ⟨49, true, (54949/250000)⟩⟩, ⟨.polynomial 28, [8], ⟨123, true, (85021/250000)⟩⟩, ⟨.polynomial 29, [6], ⟨145, false, (267243/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [81, 102, 105, 30, 16, 1, 69], ⟨137, false, (571787/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,4, true⟩, [81, 25, 106, 48, 83, 11, 75], ⟨247, false, (18147/31250)⟩⟩]
def state30 : List Endpoint := [⟨247, false, (18147/31250)⟩, ⟨137, false, (571787/1000000)⟩, ⟨145, false, (267243/500000)⟩, ⟨123, true, (85021/250000)⟩, ⟨49, true, (54949/250000)⟩, ⟨59, true, (987/10000)⟩, ⟨39, true, (208397/1000000)⟩, ⟨378, true, (317949/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [81, 96, 25, 43, 13, 101, 93], ⟨456, true, (130777/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [80, 101, 30, 42, 105, 27, 95], ⟨567, true, (98423/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [79, 98, 104, 43, 50, 18, 42], ⟨46, true, (11003/62500)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [80, 99, 105, 44, 108, 12, 39], ⟨146, true, (133319/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [81, 100, 106, 45, 42, 49, 54], ⟨467, true, (202381/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [82, 101, 107, 46, 42, 66, 64], ⟨469, true, (302211/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,9, false⟩, [83, 102, 108, 47, 26, 33, 91], ⟨679, true, (104051/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [60, 2, 104, 107, 10, 112, 58], ⟨126, true, (267637/1000000)⟩⟩]
def state31 : List Endpoint := [⟨126, true, (267637/1000000)⟩, ⟨679, true, (104051/1000000)⟩, ⟨469, true, (302211/1000000)⟩, ⟨467, true, (202381/1000000)⟩, ⟨146, true, (133319/500000)⟩, ⟨46, true, (11003/62500)⟩, ⟨567, true, (98423/1000000)⟩, ⟨456, true, (130777/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [61, 3, 105, 108, 69, 35], ⟨369, true, (99759/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [62, 4, 106, 109, 76, 101], ⟨146, false, (472123/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, true⟩, [63, 5, 107, 110, 80, 75, 62], ⟨569, false, (145673/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [81, 98, 38, 37, 29, 119, 117], ⟨17, true, (102221/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [75, 35, 108, 109, 61, 26], ⟨36, true, (48329/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,3, false⟩, [76, 36, 109, 110, 67, 24], ⟨236, true, (52199/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [16, 104, 106, 108, 26, 42, 17], ⟨237, true, (304779/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [17, 105, 107, 109, 88, 82], ⟨347, false, (114049/200000)⟩⟩]
def state32 : List Endpoint := [⟨347, false, (114049/200000)⟩, ⟨237, true, (304779/1000000)⟩, ⟨236, true, (52199/500000)⟩, ⟨36, true, (48329/500000)⟩, ⟨17, true, (102221/1000000)⟩, ⟨569, false, (145673/250000)⟩, ⟨146, false, (472123/1000000)⟩, ⟨369, true, (99759/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨347, false, (114049/200000)⟩, ⟨237, true, (304779/1000000)⟩, ⟨236, true, (52199/500000)⟩, ⟨36, true, (48329/500000)⟩, ⟨17, true, (102221/1000000)⟩, ⟨569, false, (145673/250000)⟩, ⟨146, false, (472123/1000000)⟩, ⟨369, true, (99759/1000000)⟩, ⟨126, true, (267637/1000000)⟩, ⟨679, true, (104051/1000000)⟩, ⟨469, true, (302211/1000000)⟩, ⟨467, true, (202381/1000000)⟩, ⟨146, true, (133319/500000)⟩, ⟨46, true, (11003/62500)⟩, ⟨567, true, (98423/1000000)⟩, ⟨456, true, (130777/1000000)⟩, ⟨247, false, (18147/31250)⟩, ⟨137, false, (571787/1000000)⟩, ⟨145, false, (267243/500000)⟩, ⟨123, true, (85021/250000)⟩, ⟨49, true, (54949/250000)⟩, ⟨59, true, (987/10000)⟩, ⟨39, true, (208397/1000000)⟩, ⟨378, true, (317949/1000000)⟩, ⟨138, true, (186967/500000)⟩, ⟨38, true, (74937/250000)⟩, ⟨35, true, (89183/200000)⟩, ⟨25, true, (86113/250000)⟩, ⟨289, true, (175901/500000)⟩, ⟨568, true, (119973/1000000)⟩, ⟨689, true, (81149/500000)⟩, ⟨357, true, (58957/500000)⟩, ⟨379, true, (120287/1000000)⟩, ⟨246, true, (143679/1000000)⟩, ⟨136, true, (110229/1000000)⟩, ⟨139, true, (61509/500000)⟩, ⟨14, true, (106849/1000000)⟩, ⟨245, true, (198187/1000000)⟩, ⟨125, true, (34853/100000)⟩, ⟨179, true, (107421/1000000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨349, true, (99/200)⟩, ⟨457, false, (216291/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 30, 31, 33, 35, 37, 38, 42, 43, 45, 46, 50, 51, 55, 62, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 93, 94, 95, 96, 97, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 5,9, true⟩, [18, 67, 69, 71, 46, 45], ⟨579, false, (8227/40000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [6, 10, 65, 15, 39, 9, 81], ⟨127, true, (83251/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [7, 11, 66, 16, 72, 70, 42], ⟨478, true, (111073/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [52, 65, 67, 68, 29, 28, 25], ⟨37, true, (125799/500000)⟩⟩, ⟨.polynomial 36, [7, 17, 81], ⟨34, true, (182853/500000)⟩⟩, ⟨.polynomial 86, [1, 89, 36], ⟨35, true, (28907/62500)⟩⟩, ⟨.polynomial 70, [8, 39, 83], ⟨234, true, (341077/1000000)⟩⟩, ⟨.polynomial 71, [9, 86, 80], ⟨238, true, (145199/500000)⟩⟩]
def state33 : List Endpoint := [⟨238, true, (145199/500000)⟩, ⟨234, true, (341077/1000000)⟩, ⟨35, true, (28907/62500)⟩, ⟨34, true, (182853/500000)⟩, ⟨37, true, (125799/500000)⟩, ⟨478, true, (111073/1000000)⟩, ⟨127, true, (83251/500000)⟩, ⟨579, false, (8227/40000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 37, [89, 6, 75], ⟨125, true, (176251/500000)⟩⟩, ⟨.polynomial 38, [86, 43, 21], ⟨134, true, (469867/1000000)⟩⟩, ⟨.polynomial 39, [87, 84, 21], ⟨347, true, (388381/1000000)⟩⟩, ⟨.polynomial 42, [84, 18, 41], ⟨389, true, (355057/1000000)⟩⟩, ⟨.polynomial 96, [99, 49, 39, 5, 69], ⟨24, true, (90251/500000)⟩⟩, ⟨.polynomial 87, [8, 87, 9, 90, 13], ⟨36, true, (50337/500000)⟩⟩, ⟨.polynomial 72, [7, 49, 33, 56, 62], ⟨239, true, (145839/500000)⟩⟩, ⟨.polynomial 43, [16, 88, 7, 89, 59], ⟨236, true, (5379/50000)⟩⟩]
def state34 : List Endpoint := [⟨236, true, (5379/50000)⟩, ⟨239, true, (145839/500000)⟩, ⟨36, true, (50337/500000)⟩, ⟨24, true, (90251/500000)⟩, ⟨389, true, (355057/1000000)⟩, ⟨347, true, (388381/1000000)⟩, ⟨134, true, (469867/1000000)⟩, ⟨125, true, (176251/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 97, [93, 48, 58, 90, 16], ⟨369, true, (20069/200000)⟩⟩, ⟨.polynomial 88, [12, 86, 53, 6, 65], ⟨47, true, (104727/1000000)⟩⟩, ⟨.polynomial 73, [13, 58, 38, 94, 71], ⟨48, true, (13937/125000)⟩⟩, ⟨.polynomial 89, [12, 91, 101, 97, 67], ⟨245, true, (102343/500000)⟩⟩, ⟨.polynomial 2, [13, 89, 102, 9, 68], ⟨247, true, (54523/200000)⟩⟩, ⟨.polynomial 46, [14, 62, 103, 63, 69], ⟨249, true, (77199/200000)⟩⟩, ⟨.polynomial 75, [12, 62, 98, 63, 75], ⟨148, true, (134123/1000000)⟩⟩, ⟨.polynomial 77, [42, 64, 103, 13, 78], ⟨139, true, (3983/31250)⟩⟩]
def state35 : List Endpoint := [⟨139, true, (3983/31250)⟩, ⟨148, true, (134123/1000000)⟩, ⟨249, true, (77199/200000)⟩, ⟨247, true, (54523/200000)⟩, ⟨245, true, (102343/500000)⟩, ⟨48, true, (13937/125000)⟩, ⟨47, true, (104727/1000000)⟩, ⟨369, true, (20069/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 78, [48, 65, 0, 1, 72], ⟨189, true, (31859/250000)⟩⟩, ⟨.polynomial 47, [7, 106, 109, 4, 68], ⟨27, true, (20281/125000)⟩⟩, ⟨.polynomial 91, [22, 95, 30, 15, 43], ⟨47, true, (55177/500000)⟩⟩, ⟨.polynomial 49, [16, 94, 58, 96, 70], ⟨137, true, (108847/500000)⟩⟩, ⟨.polynomial 92, [20, 68, 56, 104, 78], ⟨248, true, (13159/100000)⟩⟩, ⟨.polynomial 98, [52, 50, 91, 23, 17, 113, 88], ⟨379, true, (122551/1000000)⟩⟩, ⟨.polynomial 51, [112, 104, 99, 14, 28, 107, 46], ⟨136, true, (22373/200000)⟩⟩, ⟨.polynomial 52, [99, 32, 110, 20, 2, 105, 75], ⟨246, true, (149077/1000000)⟩⟩]
def state36 : List Endpoint := [⟨246, true, (149077/1000000)⟩, ⟨136, true, (22373/200000)⟩, ⟨379, true, (122551/1000000)⟩, ⟨248, true, (13159/100000)⟩, ⟨137, true, (108847/500000)⟩, ⟨47, true, (55177/500000)⟩, ⟨27, true, (20281/125000)⟩, ⟨189, true, (31859/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨246, true, (149077/1000000)⟩, ⟨136, true, (22373/200000)⟩, ⟨379, true, (122551/1000000)⟩, ⟨137, true, (108847/500000)⟩, ⟨47, true, (55177/500000)⟩, ⟨27, true, (20281/125000)⟩, ⟨189, true, (31859/250000)⟩, ⟨139, true, (3983/31250)⟩, ⟨148, true, (134123/1000000)⟩, ⟨249, true, (77199/200000)⟩, ⟨247, true, (54523/200000)⟩, ⟨245, true, (102343/500000)⟩, ⟨48, true, (13937/125000)⟩, ⟨369, true, (20069/200000)⟩, ⟨236, true, (5379/50000)⟩, ⟨239, true, (145839/500000)⟩, ⟨36, true, (50337/500000)⟩, ⟨24, true, (90251/500000)⟩, ⟨389, true, (355057/1000000)⟩, ⟨347, true, (388381/1000000)⟩, ⟨134, true, (469867/1000000)⟩, ⟨125, true, (176251/500000)⟩, ⟨234, true, (341077/1000000)⟩, ⟨35, true, (28907/62500)⟩, ⟨37, true, (125799/500000)⟩, ⟨478, true, (111073/1000000)⟩, ⟨127, true, (83251/500000)⟩, ⟨579, false, (8227/40000)⟩, ⟨347, false, (114049/200000)⟩, ⟨237, true, (304779/1000000)⟩, ⟨146, false, (472123/1000000)⟩, ⟨469, true, (302211/1000000)⟩, ⟨146, true, (133319/500000)⟩, ⟨46, true, (11003/62500)⟩, ⟨456, true, (130777/1000000)⟩, ⟨123, true, (85021/250000)⟩, ⟨25, true, (86113/250000)⟩, ⟨568, true, (119973/1000000)⟩, ⟨179, true, (107421/1000000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨349, true, (99/200)⟩, ⟨457, false, (216291/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 29, 30, 31, 32, 33, 38, 42, 44, 45, 47, 51, 59, 61, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 80, [72, 0, 21, 74, 35, 34, 30], ⟨235, true, (297653/1000000)⟩⟩, ⟨.polynomial 82, [23, 65, 21, 79, 36, 69, 54], ⟨357, true, (122129/1000000)⟩⟩, ⟨.polynomial 16, [86, 39, 25, 78, 38, 72, 57], ⟨68, true, (28621/250000)⟩⟩, ⟨.polynomial 17, [23, 79, 82, 73, 38, 68, 59], ⟨168, true, (10871/62500)⟩⟩, ⟨.polynomial 53, [23, 80, 14, 74, 33, 69, 60], ⟨678, true, (17011/125000)⟩⟩, ⟨.polynomial 54, [46, 81, 14, 75, 20, 70, 61], ⟨689, true, (82621/500000)⟩⟩, ⟨.polynomial 18, [81, 2, 75, 76, 78, 71, 53], ⟨568, true, (120527/1000000)⟩⟩, ⟨.polynomial 83, [6, 45, 28, 9, 42, 69, 57], ⟨279, true, (2437/20000)⟩⟩]
def state37 : List Endpoint := [⟨279, true, (2437/20000)⟩, ⟨568, true, (120527/1000000)⟩, ⟨689, true, (82621/500000)⟩, ⟨678, true, (17011/125000)⟩, ⟨168, true, (10871/62500)⟩, ⟨68, true, (28621/250000)⟩, ⟨357, true, (122129/1000000)⟩, ⟨235, true, (297653/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 57, [30, 14, 87, 26, 43, 47, 55], ⟨289, true, (181813/500000)⟩⟩, ⟨.polynomial 58, [55, 92, 44], ⟨13, true, (46021/250000)⟩⟩, ⟨.polynomial 20, [15, 91, 88], ⟨25, true, (43531/125000)⟩⟩, ⟨.polynomial 21, [27, 44, 85], ⟨34, true, (184861/500000)⟩⟩, ⟨.polynomial 93, [36, 93, 10], ⟨35, true, (466727/1000000)⟩⟩, ⟨.polynomial 84, [17, 94, 81], ⟨45, true, (148177/500000)⟩⟩, ⟨.polynomial 59, [28, 14, 88], ⟨234, true, (349657/1000000)⟩⟩, ⟨.polynomial 60, [29, 91, 85], ⟨238, true, (14679/50000)⟩⟩]
def state38 : List Endpoint := [⟨238, true, (14679/50000)⟩, ⟨234, true, (349657/1000000)⟩, ⟨45, true, (148177/500000)⟩, ⟨35, true, (466727/1000000)⟩, ⟨34, true, (184861/500000)⟩, ⟨25, true, (43531/125000)⟩, ⟨13, true, (46021/250000)⟩, ⟨289, true, (181813/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 94, [94, 8, 78], ⟨259, true, (6157/20000)⟩⟩, ⟨.polynomial 61, [91, 18, 49], ⟨134, true, (471503/1000000)⟩⟩, ⟨.polynomial 25, [92, 31, 49], ⟨349, true, (123889/250000)⟩⟩, ⟨.polynomial 99, [17, 22, 83], ⟨135, true, (432823/1000000)⟩⟩, ⟨.polynomial 63, [91, 90, 15], ⟨378, true, (40261/125000)⟩⟩, ⟨.polynomial 95, [4, 80], ⟨59, true, (100209/1000000)⟩⟩, ⟨.polynomial 68, [8, 67], ⟨49, true, (11211/50000)⟩⟩, ⟨.polynomial 28, [8], ⟨123, true, (349657/1000000)⟩⟩]
def state39 : List Endpoint := [⟨123, true, (349657/1000000)⟩, ⟨49, true, (11211/50000)⟩, ⟨59, true, (100209/1000000)⟩, ⟨378, true, (40261/125000)⟩, ⟨135, true, (432823/1000000)⟩, ⟨349, true, (123889/250000)⟩, ⟨134, true, (471503/1000000)⟩, ⟨259, true, (6157/20000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 29, [6], ⟨145, false, (528497/1000000)⟩⟩, ⟨.polynomial 100, [5], ⟨345, false, (567177/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [85, 104, 107, 31, 16, 2, 76], ⟨137, false, (568283/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [85, 97, 24, 43, 13, 102, 94], ⟨456, true, (32981/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [84, 102, 28, 42, 106, 26, 96], ⟨567, true, (99579/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [83, 99, 105, 43, 46, 17, 41], ⟨46, true, (181713/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [84, 100, 106, 44, 109, 12, 38], ⟨146, true, (268809/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [85, 101, 107, 45, 41, 50, 56], ⟨467, true, (205241/1000000)⟩⟩]
def state40 : List Endpoint := [⟨467, true, (205241/1000000)⟩, ⟨146, true, (268809/1000000)⟩, ⟨46, true, (181713/1000000)⟩, ⟨567, true, (99579/1000000)⟩, ⟨456, true, (32981/250000)⟩, ⟨137, false, (568283/1000000)⟩, ⟨345, false, (567177/1000000)⟩, ⟨145, false, (528497/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [86, 102, 108, 46, 41, 13, 71], ⟨469, true, (30333/100000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,9, false⟩, [87, 103, 109, 47, 25, 35, 93], ⟨679, true, (105531/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [62, 2, 105, 108, 22, 58], ⟨36, true, (101329/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [63, 3, 106, 109, 11, 114, 61], ⟨126, true, (54897/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [64, 4, 107, 110, 18, 39], ⟨136, true, (112399/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [65, 5, 108, 111, 18, 39], ⟨369, true, (20161/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [66, 6, 109, 112, 85, 104], ⟨146, false, (470661/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, true⟩, [67, 7, 110, 113, 88, 84, 66], ⟨569, false, (290767/500000)⟩⟩]
def state41 : List Endpoint := [⟨569, false, (290767/500000)⟩, ⟨146, false, (470661/1000000)⟩, ⟨369, true, (20161/200000)⟩, ⟨136, true, (112399/1000000)⟩, ⟨126, true, (54897/200000)⟩, ⟨36, true, (101329/1000000)⟩, ⟨679, true, (105531/1000000)⟩, ⟨469, true, (30333/100000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨569, false, (290767/500000)⟩, ⟨146, false, (470661/1000000)⟩, ⟨369, true, (20161/200000)⟩, ⟨136, true, (112399/1000000)⟩, ⟨126, true, (54897/200000)⟩, ⟨36, true, (101329/1000000)⟩, ⟨679, true, (105531/1000000)⟩, ⟨469, true, (30333/100000)⟩, ⟨467, true, (205241/1000000)⟩, ⟨146, true, (268809/1000000)⟩, ⟨46, true, (181713/1000000)⟩, ⟨567, true, (99579/1000000)⟩, ⟨456, true, (32981/250000)⟩, ⟨137, false, (568283/1000000)⟩, ⟨345, false, (567177/1000000)⟩, ⟨145, false, (528497/1000000)⟩, ⟨123, true, (349657/1000000)⟩, ⟨49, true, (11211/50000)⟩, ⟨59, true, (100209/1000000)⟩, ⟨378, true, (40261/125000)⟩, ⟨135, true, (432823/1000000)⟩, ⟨238, true, (14679/50000)⟩, ⟨234, true, (349657/1000000)⟩, ⟨35, true, (466727/1000000)⟩, ⟨34, true, (184861/500000)⟩, ⟨25, true, (43531/125000)⟩, ⟨13, true, (46021/250000)⟩, ⟨289, true, (181813/500000)⟩, ⟨568, true, (120527/1000000)⟩, ⟨689, true, (82621/500000)⟩, ⟨678, true, (17011/125000)⟩, ⟨168, true, (10871/62500)⟩, ⟨357, true, (122129/1000000)⟩, ⟨235, true, (297653/1000000)⟩, ⟨246, true, (149077/1000000)⟩, ⟨379, true, (122551/1000000)⟩, ⟨137, true, (108847/500000)⟩, ⟨47, true, (55177/500000)⟩, ⟨139, true, (3983/31250)⟩, ⟨245, true, (102343/500000)⟩, ⟨125, true, (176251/500000)⟩, ⟨237, true, (304779/1000000)⟩, ⟨179, true, (107421/1000000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨457, false, (216291/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 25, 27, 28, 29, 30, 31, 33, 34, 35, 36, 38, 39, 40, 42, 43, 44, 47, 51, 61, 69, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [52, 65, 35, 32, 26, 84, 82], ⟨17, true, (104249/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,3, false⟩, [47, 31, 74, 75, 42, 22], ⟨236, true, (27039/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [17, 69, 71, 73, 26, 25, 28], ⟨37, true, (266487/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [18, 70, 72, 74, 25, 36, 19], ⟨237, true, (63191/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [19, 71, 73, 75, 18, 54], ⟨347, false, (567057/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,9, true⟩, [20, 72, 74, 76, 53, 52], ⟨579, false, (3206/15625)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [6, 12, 71, 17, 46, 10, 85], ⟨127, true, (33823/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [7, 13, 72, 18, 77, 75, 50], ⟨478, true, (55661/500000)⟩⟩]
def state42 : List Endpoint := [⟨478, true, (55661/500000)⟩, ⟨127, true, (33823/200000)⟩, ⟨579, false, (3206/15625)⟩, ⟨347, false, (567057/1000000)⟩, ⟨237, true, (63191/200000)⟩, ⟨37, true, (266487/1000000)⟩, ⟨236, true, (27039/250000)⟩, ⟨17, true, (104249/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 36, [13, 18, 84], ⟨34, true, (188021/500000)⟩⟩, ⟨.polynomial 86, [6, 92, 41], ⟨35, true, (30101/62500)⟩⟩, ⟨.polynomial 70, [8, 44, 86], ⟨234, true, (350233/1000000)⟩⟩, ⟨.polynomial 71, [9, 89, 84], ⟨238, true, (73539/250000)⟩⟩, ⟨.polynomial 37, [92, 5, 79], ⟨125, true, (71023/200000)⟩⟩, ⟨.polynomial 38, [89, 16, 22], ⟨134, true, (14819/31250)⟩⟩, ⟨.polynomial 39, [90, 88, 22], ⟨347, true, (391241/1000000)⟩⟩, ⟨.polynomial 40, [91, 17, 22], ⟨349, true, (99427/200000)⟩⟩]
def state43 : List Endpoint := [⟨349, true, (99427/200000)⟩, ⟨347, true, (391241/1000000)⟩, ⟨134, true, (14819/31250)⟩, ⟨125, true, (71023/200000)⟩, ⟨238, true, (73539/250000)⟩, ⟨234, true, (350233/1000000)⟩, ⟨35, true, (30101/62500)⟩, ⟨34, true, (188021/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 101, [19, 89, 47], ⟨138, true, (75867/200000)⟩⟩, ⟨.polynomial 42, [90, 19, 46], ⟨389, true, (359047/1000000)⟩⟩, ⟨.polynomial 96, [104, 57, 43, 7, 76], ⟨24, true, (93629/500000)⟩⟩, ⟨.polynomial 87, [10, 93, 16, 95, 14], ⟨36, true, (105377/1000000)⟩⟩, ⟨.polynomial 72, [9, 58, 36, 4, 70], ⟨239, true, (75751/250000)⟩⟩, ⟨.polynomial 43, [17, 94, 9, 95, 67], ⟨236, true, (2757/25000)⟩⟩, ⟨.polynomial 102, [8, 96, 98, 58, 17], ⟨136, true, (4539/40000)⟩⟩, ⟨.polynomial 97, [99, 58, 7, 97, 18], ⟨369, true, (101631/1000000)⟩⟩]
def state44 : List Endpoint := [⟨369, true, (101631/1000000)⟩, ⟨136, true, (4539/40000)⟩, ⟨236, true, (2757/25000)⟩, ⟨239, true, (75751/250000)⟩, ⟨36, true, (105377/1000000)⟩, ⟨24, true, (93629/500000)⟩, ⟨389, true, (359047/1000000)⟩, ⟨138, true, (75867/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 73, [15, 67, 41, 99, 78], ⟨48, true, (114449/1000000)⟩⟩, ⟨.polynomial 89, [14, 97, 106, 102, 75], ⟨245, true, (208229/1000000)⟩⟩, ⟨.polynomial 2, [15, 95, 107, 11, 76], ⟨247, true, (6887/25000)⟩⟩, ⟨.polynomial 46, [16, 71, 108, 11, 77], ⟨249, true, (389791/1000000)⟩⟩, ⟨.polynomial 75, [14, 71, 103, 72, 82], ⟨148, true, (135157/1000000)⟩⟩, ⟨.polynomial 77, [45, 73, 108, 15, 85], ⟨139, true, (1301/10000)⟩⟩, ⟨.polynomial 78, [13, 74, 0, 1, 80], ⟨189, true, (32403/250000)⟩⟩, ⟨.polynomial 47, [68, 111, 114, 4, 76], ⟨27, true, (165899/1000000)⟩⟩]
def state45 : List Endpoint := [⟨27, true, (165899/1000000)⟩, ⟨189, true, (32403/250000)⟩, ⟨139, true, (1301/10000)⟩, ⟨148, true, (135157/1000000)⟩, ⟨249, true, (389791/1000000)⟩, ⟨247, true, (6887/25000)⟩, ⟨245, true, (208229/1000000)⟩, ⟨48, true, (114449/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 91, [29, 101, 31, 17, 45], ⟨47, true, (57691/500000)⟩⟩, ⟨.polynomial 49, [18, 100, 65, 102, 78], ⟨137, true, (3449/15625)⟩⟩, ⟨.polynomial 92, [22, 77, 61, 109, 85], ⟨248, true, (134273/1000000)⟩⟩, ⟨.polynomial 98, [54, 53, 98, 25, 17, 118, 95], ⟨379, true, (63011/500000)⟩⟩, ⟨.polynomial 103, [11, 6, 79, 62, 53, 19, 86], ⟨89, true, (94841/500000)⟩⟩, ⟨.polynomial 52, [105, 33, 115, 22, 2, 111, 83], ⟨246, true, (152099/1000000)⟩⟩, ⟨.polynomial 80, [58, 0, 25, 114, 54, 50, 39], ⟨235, true, (308047/1000000)⟩⟩, ⟨.polynomial 82, [28, 106, 25, 119, 55, 110, 95], ⟨357, true, (124577/1000000)⟩⟩]
def state46 : List Endpoint := [⟨357, true, (124577/1000000)⟩, ⟨235, true, (308047/1000000)⟩, ⟨246, true, (152099/1000000)⟩, ⟨89, true, (94841/500000)⟩, ⟨379, true, (63011/500000)⟩, ⟨248, true, (134273/1000000)⟩, ⟨137, true, (3449/15625)⟩, ⟨47, true, (57691/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨357, true, (124577/1000000)⟩, ⟨235, true, (308047/1000000)⟩, ⟨246, true, (152099/1000000)⟩, ⟨89, true, (94841/500000)⟩, ⟨379, true, (63011/500000)⟩, ⟨137, true, (3449/15625)⟩, ⟨47, true, (57691/500000)⟩, ⟨27, true, (165899/1000000)⟩, ⟨189, true, (32403/250000)⟩, ⟨139, true, (1301/10000)⟩, ⟨148, true, (135157/1000000)⟩, ⟨249, true, (389791/1000000)⟩, ⟨247, true, (6887/25000)⟩, ⟨245, true, (208229/1000000)⟩, ⟨48, true, (114449/1000000)⟩, ⟨369, true, (101631/1000000)⟩, ⟨136, true, (4539/40000)⟩, ⟨236, true, (2757/25000)⟩, ⟨239, true, (75751/250000)⟩, ⟨36, true, (105377/1000000)⟩, ⟨24, true, (93629/500000)⟩, ⟨389, true, (359047/1000000)⟩, ⟨349, true, (99427/200000)⟩, ⟨347, true, (391241/1000000)⟩, ⟨134, true, (14819/31250)⟩, ⟨125, true, (71023/200000)⟩, ⟨234, true, (350233/1000000)⟩, ⟨35, true, (30101/62500)⟩, ⟨478, true, (55661/500000)⟩, ⟨127, true, (33823/200000)⟩, ⟨579, false, (3206/15625)⟩, ⟨347, false, (567057/1000000)⟩, ⟨237, true, (63191/200000)⟩, ⟨37, true, (266487/1000000)⟩, ⟨469, true, (30333/100000)⟩, ⟨146, true, (268809/1000000)⟩, ⟨46, true, (181713/1000000)⟩, ⟨123, true, (349657/1000000)⟩, ⟨135, true, (432823/1000000)⟩, ⟨25, true, (43531/125000)⟩, ⟨568, true, (120527/1000000)⟩, ⟨179, true, (107421/1000000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨457, false, (216291/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 32, 33, 34, 35, 36, 37, 47, 49, 50, 56, 60, 65, 68, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 16, [85, 40, 27, 77, 39, 72, 57], ⟨68, true, (5869/50000)⟩⟩, ⟨.polynomial 17, [25, 78, 81, 73, 38, 68, 59], ⟨168, true, (175897/1000000)⟩⟩, ⟨.polynomial 53, [25, 79, 14, 74, 34, 69, 60], ⟨678, true, (13847/100000)⟩⟩, ⟨.polynomial 54, [25, 80, 14, 75, 21, 70, 61], ⟨689, true, (83837/500000)⟩⟩, ⟨.polynomial 18, [80, 2, 75, 76, 42, 71, 53], ⟨568, true, (121947/1000000)⟩⟩, ⟨.polynomial 83, [6, 46, 30, 9, 42, 69, 57], ⟨279, true, (15739/125000)⟩⟩, ⟨.polynomial 57, [32, 14, 86, 27, 43, 48, 55], ⟨289, true, (185653/500000)⟩⟩, ⟨.polynomial 58, [55, 91, 44], ⟨13, true, (193657/1000000)⟩⟩]
def state47 : List Endpoint := [⟨13, true, (193657/1000000)⟩, ⟨289, true, (185653/500000)⟩, ⟨279, true, (15739/125000)⟩, ⟨568, true, (121947/1000000)⟩, ⟨689, true, (83837/500000)⟩, ⟨678, true, (13847/100000)⟩, ⟨168, true, (175897/1000000)⟩, ⟨68, true, (5869/50000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 20, [15, 90, 87], ⟨25, true, (351899/1000000)⟩⟩, ⟨.polynomial 21, [28, 45, 84], ⟨34, true, (38009/100000)⟩⟩, ⟨.polynomial 93, [43, 92, 10], ⟨35, true, (15127/31250)⟩⟩, ⟨.polynomial 84, [17, 93, 81], ⟨45, true, (150691/500000)⟩⟩, ⟨.polynomial 59, [29, 14, 87], ⟨234, true, (355379/1000000)⟩⟩, ⟨.polynomial 60, [30, 90, 85], ⟨238, true, (7407/25000)⟩⟩, ⟨.polynomial 94, [93, 8, 78], ⟨259, true, (38989/125000)⟩⟩, ⟨.polynomial 61, [90, 31, 50], ⟨134, true, (118821/250000)⟩⟩]
def state48 : List Endpoint := [⟨134, true, (118821/250000)⟩, ⟨259, true, (38989/125000)⟩, ⟨238, true, (7407/25000)⟩, ⟨234, true, (355379/1000000)⟩, ⟨45, true, (150691/500000)⟩, ⟨35, true, (15127/31250)⟩, ⟨34, true, (38009/100000)⟩, ⟨25, true, (351899/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 25, [91, 31, 50], ⟨349, true, (497961/1000000)⟩⟩, ⟨.polynomial 99, [17, 22, 83], ⟨135, true, (438313/1000000)⟩⟩, ⟨.polynomial 63, [91, 90, 15], ⟨378, true, (32447/100000)⟩⟩, ⟨.polynomial 95, [4, 80], ⟨59, true, (101531/1000000)⟩⟩, ⟨.polynomial 68, [8, 67], ⟨49, true, (9121/40000)⟩⟩, ⟨.polynomial 28, [8], ⟨123, true, (355379/1000000)⟩⟩, ⟨.polynomial 29, [6], ⟨145, false, (131179/250000)⟩⟩, ⟨.polynomial 100, [5], ⟨345, false, (561687/1000000)⟩⟩]
def state49 : List Endpoint := [⟨345, false, (561687/1000000)⟩, ⟨145, false, (131179/250000)⟩, ⟨123, true, (355379/1000000)⟩, ⟨49, true, (9121/40000)⟩, ⟨59, true, (101531/1000000)⟩, ⟨378, true, (32447/100000)⟩, ⟨135, true, (438313/1000000)⟩, ⟨349, true, (497961/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [85, 103, 106, 31, 16, 2, 76], ⟨137, false, (283111/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [85, 97, 24, 44, 13, 101, 94], ⟨456, true, (13289/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [84, 101, 28, 43, 105, 26, 96], ⟨567, true, (100277/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [83, 99, 104, 44, 47, 17, 41], ⟨46, true, (187073/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [84, 100, 105, 45, 108, 12, 38], ⟨146, true, (27021/100000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [85, 101, 106, 46, 41, 52, 57], ⟨467, true, (206611/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [86, 102, 107, 47, 41, 13, 72], ⟨469, true, (304661/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,9, false⟩, [87, 103, 108, 48, 25, 35, 93], ⟨679, true, (26787/250000)⟩⟩]
def state50 : List Endpoint := [⟨679, true, (26787/250000)⟩, ⟨469, true, (304661/1000000)⟩, ⟨467, true, (206611/1000000)⟩, ⟨146, true, (27021/100000)⟩, ⟨46, true, (187073/1000000)⟩, ⟨567, true, (100277/1000000)⟩, ⟨456, true, (13289/100000)⟩, ⟨137, false, (283111/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [63, 2, 105, 107, 22, 65], ⟨36, true, (106041/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [64, 3, 106, 108, 11, 113, 62], ⟨126, true, (69713/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [65, 4, 107, 109, 18, 39], ⟨136, true, (2283/20000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [66, 5, 108, 110, 18, 39], ⟨369, true, (1599/15625)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [67, 6, 109, 111, 85, 104], ⟨146, false, (469253/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, true⟩, [68, 7, 110, 112, 88, 84, 67], ⟨569, false, (58049/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [89, 102, 42, 38, 30, 121, 119], ⟨17, true, (105431/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,3, false⟩, [84, 36, 111, 112, 71, 25], ⟨236, true, (13833/125000)⟩⟩]
def state51 : List Endpoint := [⟨236, true, (13833/125000)⟩, ⟨17, true, (105431/1000000)⟩, ⟨569, false, (58049/100000)⟩, ⟨146, false, (469253/1000000)⟩, ⟨369, true, (1599/15625)⟩, ⟨136, true, (2283/20000)⟩, ⟨126, true, (69713/250000)⟩, ⟨36, true, (106041/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨236, true, (13833/125000)⟩, ⟨17, true, (105431/1000000)⟩, ⟨569, false, (58049/100000)⟩, ⟨146, false, (469253/1000000)⟩, ⟨369, true, (1599/15625)⟩, ⟨136, true, (2283/20000)⟩, ⟨126, true, (69713/250000)⟩, ⟨36, true, (106041/1000000)⟩, ⟨679, true, (26787/250000)⟩, ⟨469, true, (304661/1000000)⟩, ⟨467, true, (206611/1000000)⟩, ⟨146, true, (27021/100000)⟩, ⟨46, true, (187073/1000000)⟩, ⟨567, true, (100277/1000000)⟩, ⟨456, true, (13289/100000)⟩, ⟨137, false, (283111/500000)⟩, ⟨345, false, (561687/1000000)⟩, ⟨145, false, (131179/250000)⟩, ⟨123, true, (355379/1000000)⟩, ⟨49, true, (9121/40000)⟩, ⟨59, true, (101531/1000000)⟩, ⟨378, true, (32447/100000)⟩, ⟨135, true, (438313/1000000)⟩, ⟨234, true, (355379/1000000)⟩, ⟨35, true, (15127/31250)⟩, ⟨34, true, (38009/100000)⟩, ⟨25, true, (351899/1000000)⟩, ⟨13, true, (193657/1000000)⟩, ⟨289, true, (185653/500000)⟩, ⟨568, true, (121947/1000000)⟩, ⟨689, true, (83837/500000)⟩, ⟨168, true, (175897/1000000)⟩, ⟨68, true, (5869/50000)⟩, ⟨357, true, (124577/1000000)⟩, ⟨235, true, (308047/1000000)⟩, ⟨246, true, (152099/1000000)⟩, ⟨89, true, (94841/500000)⟩, ⟨379, true, (63011/500000)⟩, ⟨137, true, (3449/15625)⟩, ⟨47, true, (57691/500000)⟩, ⟨139, true, (1301/10000)⟩, ⟨245, true, (208229/1000000)⟩, ⟨125, true, (71023/200000)⟩, ⟨179, true, (107421/1000000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨457, false, (216291/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 27, 29, 30, 31, 32, 33, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 49, 53, 65, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [17, 68, 70, 72, 25, 24, 27], ⟨37, true, (278171/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [18, 69, 71, 73, 24, 35, 19], ⟨237, true, (12993/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [19, 70, 72, 74, 18, 53], ⟨347, false, (22599/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,9, true⟩, [20, 71, 73, 75, 52, 51], ⟨579, false, (51217/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [6, 12, 70, 17, 46, 10, 84], ⟨127, true, (42789/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [7, 13, 71, 18, 76, 74, 49], ⟨478, true, (111483/1000000)⟩⟩, ⟨.polynomial 36, [13, 18, 83], ⟨34, true, (193057/500000)⟩⟩, ⟨.polynomial 86, [6, 91, 40], ⟨35, true, (123937/250000)⟩⟩]
def state52 : List Endpoint := [⟨35, true, (123937/250000)⟩, ⟨34, true, (193057/500000)⟩, ⟨478, true, (111483/1000000)⟩, ⟨127, true, (42789/250000)⟩, ⟨579, false, (51217/250000)⟩, ⟨347, false, (22599/40000)⟩, ⟨237, true, (12993/40000)⟩, ⟨37, true, (278171/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 104, [15, 40, 82], ⟨38, true, (316421/1000000)⟩⟩, ⟨.polynomial 70, [9, 44, 86], ⟨234, true, (355763/1000000)⟩⟩, ⟨.polynomial 71, [10, 89, 84], ⟨238, true, (37083/125000)⟩⟩, ⟨.polynomial 37, [92, 6, 79], ⟨125, true, (89289/250000)⟩⟩, ⟨.polynomial 38, [89, 17, 23], ⟨134, true, (5967/12500)⟩⟩, ⟨.polynomial 39, [90, 88, 23], ⟨347, true, (392611/1000000)⟩⟩, ⟨.polynomial 40, [91, 18, 23], ⟨349, true, (499997/1000000)⟩⟩, ⟨.polynomial 101, [20, 89, 46], ⟨138, true, (383047/1000000)⟩⟩]
def state53 : List Endpoint := [⟨138, true, (383047/1000000)⟩, ⟨349, true, (499997/1000000)⟩, ⟨347, true, (392611/1000000)⟩, ⟨134, true, (5967/12500)⟩, ⟨125, true, (89289/250000)⟩, ⟨238, true, (37083/125000)⟩, ⟨234, true, (355763/1000000)⟩, ⟨38, true, (316421/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 42, [90, 20, 46], ⟨389, true, (36301/100000)⟩⟩, ⟨.polynomial 96, [104, 58, 43, 7, 76], ⟨24, true, (191979/1000000)⟩⟩, ⟨.polynomial 87, [11, 93, 17, 95, 15], ⟨36, true, (109347/1000000)⟩⟩, ⟨.polynomial 72, [9, 59, 37, 4, 70], ⟨239, true, (155321/500000)⟩⟩, ⟨.polynomial 43, [18, 94, 9, 95, 67], ⟨236, true, (7021/62500)⟩⟩, ⟨.polynomial 102, [8, 96, 98, 59, 18], ⟨136, true, (3591/31250)⟩⟩, ⟨.polynomial 97, [99, 59, 7, 97, 19], ⟨369, true, (12881/125000)⟩⟩, ⟨.polynomial 2, [13, 93, 105, 9, 74], ⟨247, true, (277/1000)⟩⟩]
def state54 : List Endpoint := [⟨247, true, (277/1000)⟩, ⟨369, true, (12881/125000)⟩, ⟨136, true, (3591/31250)⟩, ⟨236, true, (7021/62500)⟩, ⟨239, true, (155321/500000)⟩, ⟨36, true, (109347/1000000)⟩, ⟨24, true, (191979/1000000)⟩, ⟨389, true, (36301/100000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 46, [14, 69, 106, 9, 75], ⟨249, true, (39301/100000)⟩⟩, ⟨.polynomial 105, [107, 39, 60, 98, 28], ⟨245, true, (337/1600)⟩⟩, ⟨.polynomial 75, [13, 70, 102, 71, 81], ⟨148, true, (33977/250000)⟩⟩, ⟨.polynomial 77, [45, 72, 107, 14, 84], ⟨139, true, (131741/1000000)⟩⟩, ⟨.polynomial 78, [12, 73, 0, 1, 79], ⟨189, true, (131087/1000000)⟩⟩, ⟨.polynomial 47, [68, 110, 113, 5, 75], ⟨27, true, (84357/500000)⟩⟩, ⟨.polynomial 91, [29, 100, 31, 16, 45], ⟨47, true, (118793/1000000)⟩⟩, ⟨.polynomial 49, [17, 99, 64, 101, 77], ⟨137, true, (111189/500000)⟩⟩]
def state55 : List Endpoint := [⟨137, true, (111189/500000)⟩, ⟨47, true, (118793/1000000)⟩, ⟨27, true, (84357/500000)⟩, ⟨189, true, (131087/1000000)⟩, ⟨139, true, (131741/1000000)⟩, ⟨148, true, (33977/250000)⟩, ⟨245, true, (337/1600)⟩, ⟨249, true, (39301/100000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 106, [23, 76, 68, 108, 84], ⟨48, true, (58641/500000)⟩⟩, ⟨.polynomial 92, [22, 77, 61, 109, 85], ⟨248, true, (27207/200000)⟩⟩, ⟨.polynomial 98, [55, 54, 98, 26, 17, 118, 95], ⟨379, true, (128703/1000000)⟩⟩, ⟨.polynomial 103, [2, 7, 79, 62, 54, 19, 86], ⟨89, true, (49073/250000)⟩⟩, ⟨.polynomial 52, [105, 34, 115, 22, 2, 111, 83], ⟨246, true, (38567/250000)⟩⟩, ⟨.polynomial 80, [59, 0, 25, 114, 55, 51, 40], ⟨235, true, (315521/1000000)⟩⟩, ⟨.polynomial 82, [28, 106, 25, 119, 56, 110, 95], ⟨357, true, (25221/200000)⟩⟩, ⟨.polynomial 16, [126, 68, 31, 118, 65, 113, 98], ⟨68, true, (14969/125000)⟩⟩]
def state56 : List Endpoint := [⟨68, true, (14969/125000)⟩, ⟨357, true, (25221/200000)⟩, ⟨235, true, (315521/1000000)⟩, ⟨246, true, (38567/250000)⟩, ⟨89, true, (49073/250000)⟩, ⟨379, true, (128703/1000000)⟩, ⟨248, true, (27207/200000)⟩, ⟨48, true, (58641/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨68, true, (14969/125000)⟩, ⟨357, true, (25221/200000)⟩, ⟨235, true, (315521/1000000)⟩, ⟨246, true, (38567/250000)⟩, ⟨89, true, (49073/250000)⟩, ⟨379, true, (128703/1000000)⟩, ⟨48, true, (58641/500000)⟩, ⟨137, true, (111189/500000)⟩, ⟨47, true, (118793/1000000)⟩, ⟨27, true, (84357/500000)⟩, ⟨189, true, (131087/1000000)⟩, ⟨139, true, (131741/1000000)⟩, ⟨148, true, (33977/250000)⟩, ⟨245, true, (337/1600)⟩, ⟨249, true, (39301/100000)⟩, ⟨247, true, (277/1000)⟩, ⟨369, true, (12881/125000)⟩, ⟨136, true, (3591/31250)⟩, ⟨236, true, (7021/62500)⟩, ⟨239, true, (155321/500000)⟩, ⟨36, true, (109347/1000000)⟩, ⟨24, true, (191979/1000000)⟩, ⟨389, true, (36301/100000)⟩, ⟨349, true, (499997/1000000)⟩, ⟨347, true, (392611/1000000)⟩, ⟨134, true, (5967/12500)⟩, ⟨125, true, (89289/250000)⟩, ⟨234, true, (355763/1000000)⟩, ⟨478, true, (111483/1000000)⟩, ⟨127, true, (42789/250000)⟩, ⟨579, false, (51217/250000)⟩, ⟨347, false, (22599/40000)⟩, ⟨237, true, (12993/40000)⟩, ⟨37, true, (278171/1000000)⟩, ⟨469, true, (304661/1000000)⟩, ⟨146, true, (27021/100000)⟩, ⟨46, true, (187073/1000000)⟩, ⟨123, true, (355379/1000000)⟩, ⟨135, true, (438313/1000000)⟩, ⟨179, true, (107421/1000000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨457, false, (216291/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 30, 34, 35, 36, 37, 38, 39, 49, 51, 52, 58, 62, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 17, [25, 75, 78, 70, 37, 65, 56], ⟨168, true, (177147/1000000)⟩⟩, ⟨.polynomial 53, [25, 76, 16, 71, 33, 66, 57], ⟨678, true, (140127/1000000)⟩⟩, ⟨.polynomial 54, [25, 77, 16, 72, 21, 67, 58], ⟨689, true, (169607/1000000)⟩⟩, ⟨.polynomial 18, [77, 2, 72, 73, 41, 68, 50], ⟨568, true, (122869/1000000)⟩⟩, ⟨.polynomial 83, [6, 43, 30, 9, 41, 66, 54], ⟨279, true, (128821/1000000)⟩⟩, ⟨.polynomial 57, [32, 15, 83, 27, 42, 45, 52], ⟨289, true, (94237/250000)⟩⟩, ⟨.polynomial 58, [52, 88, 43], ⟨13, true, (199379/1000000)⟩⟩, ⟨.polynomial 20, [16, 87, 84], ⟨25, true, (177357/500000)⟩⟩]
def state57 : List Endpoint := [⟨25, true, (177357/500000)⟩, ⟨13, true, (199379/1000000)⟩, ⟨289, true, (94237/250000)⟩, ⟨279, true, (128821/1000000)⟩, ⟨568, true, (122869/1000000)⟩, ⟨689, true, (169607/1000000)⟩, ⟨678, true, (140127/1000000)⟩, ⟨168, true, (177147/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 21, [28, 44, 81], ⟨34, true, (19471/50000)⟩⟩, ⟨.polynomial 93, [42, 89, 10], ⟨35, true, (124319/250000)⟩⟩, ⟨.polynomial 84, [18, 90, 78], ⟨45, true, (304793/1000000)⟩⟩, ⟨.polynomial 59, [29, 14, 84], ⟨234, true, (89901/250000)⟩⟩, ⟨.polynomial 94, [89, 7, 74], ⟨259, true, (314821/1000000)⟩⟩, ⟨.polynomial 61, [86, 30, 48], ⟨134, true, (239061/500000)⟩⟩, ⟨.polynomial 25, [87, 30, 48], ⟨349, true, (500709/1000000)⟩⟩, ⟨.polynomial 99, [16, 22, 79], ⟨135, true, (441483/1000000)⟩⟩]
def state58 : List Endpoint := [⟨135, true, (441483/1000000)⟩, ⟨349, true, (500709/1000000)⟩, ⟨134, true, (239061/500000)⟩, ⟨259, true, (314821/1000000)⟩, ⟨234, true, (89901/250000)⟩, ⟨45, true, (304793/1000000)⟩, ⟨35, true, (124319/250000)⟩, ⟨34, true, (19471/50000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 63, [87, 86, 14], ⟨378, true, (326127/1000000)⟩⟩, ⟨.polynomial 95, [4, 76], ⟨59, true, (51239/500000)⟩⟩, ⟨.polynomial 28, [6], ⟨123, true, (89901/250000)⟩⟩, ⟨.polynomial 29, [5], ⟨145, false, (260939/500000)⟩⟩, ⟨.polynomial 100, [4], ⟨345, false, (558517/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [80, 98, 101, 30, 14, 2, 71], ⟨137, false, (564881/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [80, 92, 22, 42, 11, 96, 89], ⟨456, true, (133567/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [79, 96, 26, 41, 100, 24, 91], ⟨567, true, (50369/500000)⟩⟩]
def state59 : List Endpoint := [⟨567, true, (50369/500000)⟩, ⟨456, true, (133567/1000000)⟩, ⟨137, false, (564881/1000000)⟩, ⟨345, false, (558517/1000000)⟩, ⟨145, false, (260939/500000)⟩, ⟨123, true, (89901/250000)⟩, ⟨59, true, (51239/500000)⟩, ⟨378, true, (326127/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [78, 94, 99, 42, 45, 15, 30], ⟨46, true, (38341/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [79, 95, 100, 43, 103, 11, 37], ⟨146, true, (16953/62500)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [80, 96, 101, 44, 41, 50, 54], ⟨467, true, (207323/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [81, 97, 102, 45, 41, 12, 67], ⟨469, true, (305941/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,9, false⟩, [82, 98, 103, 46, 23, 33, 88], ⟨679, true, (108347/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [60, 2, 100, 102, 20, 62], ⟨36, true, (109891/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [61, 3, 101, 103, 18, 62], ⟨236, true, (112663/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [62, 4, 102, 104, 12, 109, 60], ⟨126, true, (140999/500000)⟩⟩]
def state60 : List Endpoint := [⟨126, true, (140999/500000)⟩, ⟨236, true, (112663/1000000)⟩, ⟨36, true, (109891/1000000)⟩, ⟨679, true, (108347/1000000)⟩, ⟨469, true, (305941/1000000)⟩, ⟨467, true, (207323/1000000)⟩, ⟨146, true, (16953/62500)⟩, ⟨46, true, (38341/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [63, 5, 103, 105, 18, 39], ⟨136, true, (28827/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [64, 6, 104, 106, 18, 38], ⟨369, true, (51803/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [65, 7, 105, 107, 81, 100], ⟨146, false, (234163/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, true⟩, [66, 8, 106, 108, 84, 80, 65], ⟨569, false, (289901/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [85, 98, 41, 37, 29, 117, 115], ⟨17, true, (53069/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [17, 101, 103, 105, 28, 27, 30], ⟨37, true, (28633/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [18, 102, 104, 106, 26, 40, 19], ⟨237, true, (10351/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [19, 103, 105, 107, 18, 86], ⟨347, false, (281781/500000)⟩⟩]
def state61 : List Endpoint := [⟨347, false, (281781/500000)⟩, ⟨237, true, (10351/31250)⟩, ⟨37, true, (28633/100000)⟩, ⟨17, true, (53069/500000)⟩, ⟨569, false, (289901/500000)⟩, ⟨146, false, (234163/500000)⟩, ⟨369, true, (51803/500000)⟩, ⟨136, true, (28827/250000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨347, false, (281781/500000)⟩, ⟨237, true, (10351/31250)⟩, ⟨37, true, (28633/100000)⟩, ⟨17, true, (53069/500000)⟩, ⟨569, false, (289901/500000)⟩, ⟨146, false, (234163/500000)⟩, ⟨369, true, (51803/500000)⟩, ⟨136, true, (28827/250000)⟩, ⟨126, true, (140999/500000)⟩, ⟨236, true, (112663/1000000)⟩, ⟨36, true, (109891/1000000)⟩, ⟨679, true, (108347/1000000)⟩, ⟨469, true, (305941/1000000)⟩, ⟨467, true, (207323/1000000)⟩, ⟨146, true, (16953/62500)⟩, ⟨46, true, (38341/200000)⟩, ⟨567, true, (50369/500000)⟩, ⟨456, true, (133567/1000000)⟩, ⟨137, false, (564881/1000000)⟩, ⟨145, false, (260939/500000)⟩, ⟨123, true, (89901/250000)⟩, ⟨59, true, (51239/500000)⟩, ⟨378, true, (326127/1000000)⟩, ⟨135, true, (441483/1000000)⟩, ⟨25, true, (177357/500000)⟩, ⟨289, true, (94237/250000)⟩, ⟨568, true, (122869/1000000)⟩, ⟨689, true, (169607/1000000)⟩, ⟨168, true, (177147/1000000)⟩, ⟨68, true, (14969/125000)⟩, ⟨357, true, (25221/200000)⟩, ⟨246, true, (38567/250000)⟩, ⟨89, true, (49073/250000)⟩, ⟨379, true, (128703/1000000)⟩, ⟨137, true, (111189/500000)⟩, ⟨47, true, (118793/1000000)⟩, ⟨139, true, (131741/1000000)⟩, ⟨245, true, (337/1600)⟩, ⟨125, true, (89289/250000)⟩, ⟨179, true, (107421/1000000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨457, false, (216291/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 32, 34, 36, 37, 39, 40, 41, 43, 44, 45, 47, 48, 51, 53, 66, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 5,9, true⟩, [19, 64, 66, 68, 45, 44], ⟨579, false, (51157/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [5, 12, 63, 17, 39, 9, 77], ⟨127, true, (172677/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [6, 13, 64, 18, 69, 67, 42], ⟨478, true, (11159/100000)⟩⟩, ⟨.polynomial 36, [13, 18, 76], ⟨34, true, (98649/250000)⟩⟩, ⟨.polynomial 86, [6, 84, 34], ⟨35, true, (101087/200000)⟩⟩, ⟨.polynomial 104, [15, 34, 75], ⟨38, true, (322643/1000000)⟩⟩, ⟨.polynomial 70, [15, 37, 79], ⟨234, true, (359931/1000000)⟩⟩, ⟨.polynomial 71, [16, 82, 77], ⟨238, true, (298663/1000000)⟩⟩]
def state62 : List Endpoint := [⟨238, true, (298663/1000000)⟩, ⟨234, true, (359931/1000000)⟩, ⟨38, true, (322643/1000000)⟩, ⟨35, true, (101087/200000)⟩, ⟨34, true, (98649/250000)⟩, ⟨478, true, (11159/100000)⟩, ⟨127, true, (172677/1000000)⟩, ⟨579, false, (51157/250000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 37, [85, 6, 72], ⟨125, true, (358677/1000000)⟩⟩, ⟨.polynomial 38, [82, 16, 23], ⟨134, true, (119889/250000)⟩⟩, ⟨.polynomial 39, [83, 81, 23], ⟨347, true, (393323/1000000)⟩⟩, ⟨.polynomial 40, [84, 17, 23], ⟨349, true, (502547/1000000)⟩⟩, ⟨.polynomial 101, [19, 82, 40], ⟨138, true, (77091/200000)⟩⟩, ⟨.polynomial 42, [83, 19, 40], ⟨389, true, (366213/1000000)⟩⟩, ⟨.polynomial 96, [97, 51, 38, 7, 69], ⟨24, true, (12223/62500)⟩⟩, ⟨.polynomial 87, [11, 86, 17, 88, 15], ⟨36, true, (112367/1000000)⟩⟩]
def state63 : List Endpoint := [⟨36, true, (112367/1000000)⟩, ⟨24, true, (12223/62500)⟩, ⟨389, true, (366213/1000000)⟩, ⟨138, true, (77091/200000)⟩, ⟨349, true, (502547/1000000)⟩, ⟨347, true, (393323/1000000)⟩, ⟨134, true, (119889/250000)⟩, ⟨125, true, (358677/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 72, [9, 52, 36, 4, 63], ⟨239, true, (63283/200000)⟩⟩, ⟨.polynomial 107, [10, 88, 18, 90, 17], ⟨236, true, (14257/125000)⟩⟩, ⟨.polynomial 102, [8, 89, 91, 52, 18], ⟨136, true, (57917/500000)⟩⟩, ⟨.polynomial 97, [92, 52, 7, 90, 19], ⟨369, true, (104169/1000000)⟩⟩, ⟨.polynomial 2, [13, 86, 98, 9, 67], ⟨247, true, (277957/1000000)⟩⟩, ⟨.polynomial 46, [14, 62, 99, 9, 68], ⟨249, true, (395667/1000000)⟩⟩, ⟨.polynomial 75, [12, 62, 94, 63, 73], ⟨148, true, (136431/1000000)⟩⟩, ⟨.polynomial 77, [43, 64, 99, 13, 76], ⟨139, true, (66469/500000)⟩⟩]
def state64 : List Endpoint := [⟨139, true, (66469/500000)⟩, ⟨148, true, (136431/1000000)⟩, ⟨249, true, (395667/1000000)⟩, ⟨247, true, (277957/1000000)⟩, ⟨369, true, (104169/1000000)⟩, ⟨136, true, (57917/500000)⟩, ⟨236, true, (14257/125000)⟩, ⟨239, true, (63283/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 78, [11, 65, 0, 1, 71], ⟨189, true, (132077/1000000)⟩⟩, ⟨.polynomial 47, [60, 102, 105, 4, 67], ⟨27, true, (170593/1000000)⟩⟩, ⟨.polynomial 91, [28, 92, 29, 15, 44], ⟨47, true, (121043/1000000)⟩⟩, ⟨.polynomial 49, [16, 91, 57, 93, 69], ⟨137, true, (223341/1000000)⟩⟩, ⟨.polynomial 106, [22, 68, 60, 100, 76], ⟨48, true, (14997/125000)⟩⟩, ⟨.polynomial 92, [21, 69, 54, 101, 77], ⟨248, true, (1099/8000)⟩⟩, ⟨.polynomial 98, [52, 51, 90, 25, 16, 110, 87], ⟨379, true, (26123/200000)⟩⟩, ⟨.polynomial 52, [96, 32, 106, 20, 1, 102, 74], ⟨246, true, (155797/1000000)⟩⟩]
def state65 : List Endpoint := [⟨246, true, (155797/1000000)⟩, ⟨379, true, (26123/200000)⟩, ⟨248, true, (1099/8000)⟩, ⟨48, true, (14997/125000)⟩, ⟨137, true, (223341/1000000)⟩, ⟨47, true, (121043/1000000)⟩, ⟨27, true, (170593/1000000)⟩, ⟨189, true, (132077/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 80, [55, 0, 23, 105, 52, 49, 37], ⟨235, true, (80163/250000)⟩⟩, ⟨.polynomial 82, [26, 97, 23, 110, 53, 101, 86], ⟨357, true, (127229/1000000)⟩⟩, ⟨.polynomial 16, [117, 60, 29, 109, 58, 104, 89], ⟨68, true, (12141/100000)⟩⟩, ⟨.polynomial 17, [25, 110, 113, 105, 55, 100, 91], ⟨168, true, (44513/250000)⟩⟩, ⟨.polynomial 53, [25, 111, 15, 106, 37, 101, 92], ⟨678, true, (28253/200000)⟩⟩, ⟨.polynomial 54, [25, 112, 15, 107, 20, 102, 93], ⟨689, true, (85577/500000)⟩⟩, ⟨.polynomial 18, [112, 2, 107, 108, 61, 103, 85], ⟨568, true, (123433/1000000)⟩⟩, ⟨.polynomial 83, [6, 78, 30, 8, 59, 101, 89], ⟨279, true, (130903/1000000)⟩⟩]
def state66 : List Endpoint := [⟨279, true, (130903/1000000)⟩, ⟨568, true, (123433/1000000)⟩, ⟨689, true, (85577/500000)⟩, ⟨678, true, (28253/200000)⟩, ⟨168, true, (44513/250000)⟩, ⟨68, true, (12141/100000)⟩, ⟨357, true, (127229/1000000)⟩, ⟨235, true, (80163/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨279, true, (130903/1000000)⟩, ⟨568, true, (123433/1000000)⟩, ⟨689, true, (85577/500000)⟩, ⟨678, true, (28253/200000)⟩, ⟨168, true, (44513/250000)⟩, ⟨68, true, (12141/100000)⟩, ⟨357, true, (127229/1000000)⟩, ⟨235, true, (80163/250000)⟩, ⟨246, true, (155797/1000000)⟩, ⟨379, true, (26123/200000)⟩, ⟨248, true, (1099/8000)⟩, ⟨48, true, (14997/125000)⟩, ⟨137, true, (223341/1000000)⟩, ⟨47, true, (121043/1000000)⟩, ⟨27, true, (170593/1000000)⟩, ⟨189, true, (132077/1000000)⟩, ⟨139, true, (66469/500000)⟩, ⟨148, true, (136431/1000000)⟩, ⟨249, true, (395667/1000000)⟩, ⟨247, true, (277957/1000000)⟩, ⟨369, true, (104169/1000000)⟩, ⟨136, true, (57917/500000)⟩, ⟨236, true, (14257/125000)⟩, ⟨36, true, (112367/1000000)⟩, ⟨24, true, (12223/62500)⟩, ⟨389, true, (366213/1000000)⟩, ⟨347, true, (393323/1000000)⟩, ⟨125, true, (358677/1000000)⟩, ⟨234, true, (359931/1000000)⟩, ⟨478, true, (11159/100000)⟩, ⟨127, true, (172677/1000000)⟩, ⟨579, false, (51157/250000)⟩, ⟨347, false, (281781/500000)⟩, ⟨237, true, (10351/31250)⟩, ⟨37, true, (28633/100000)⟩, ⟨469, true, (305941/1000000)⟩, ⟨146, true, (16953/62500)⟩, ⟨46, true, (38341/200000)⟩, ⟨123, true, (89901/250000)⟩, ⟨179, true, (107421/1000000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨457, false, (216291/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 29, 31, 33, 37, 38, 39, 40, 41, 42, 52, 54, 55, 60, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 57, [28, 15, 78, 25, 38, 40, 47], ⟨289, true, (381257/1000000)⟩⟩, ⟨.polynomial 58, [47, 83, 39], ⟨13, true, (50901/250000)⟩⟩, ⟨.polynomial 20, [16, 82, 79], ⟨25, true, (356593/1000000)⟩⟩, ⟨.polynomial 21, [26, 40, 76], ⟨34, true, (24817/62500)⟩⟩, ⟨.polynomial 93, [38, 84, 10], ⟨35, true, (506559/1000000)⟩⟩, ⟨.polynomial 84, [18, 85, 73], ⟨45, true, (307043/1000000)⟩⟩, ⟨.polynomial 59, [28, 14, 79], ⟨234, true, (362853/1000000)⟩⟩, ⟨.polynomial 94, [84, 7, 69], ⟨259, true, (316903/1000000)⟩⟩]
def state67 : List Endpoint := [⟨259, true, (316903/1000000)⟩, ⟨234, true, (362853/1000000)⟩, ⟨45, true, (307043/1000000)⟩, ⟨35, true, (506559/1000000)⟩, ⟨34, true, (24817/62500)⟩, ⟨25, true, (356593/1000000)⟩, ⟨13, true, (50901/250000)⟩, ⟨289, true, (381257/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 61, [81, 29, 44], ⟨134, true, (240041/500000)⟩⟩, ⟨.polynomial 25, [82, 29, 44], ⟨349, true, (50311/100000)⟩⟩, ⟨.polynomial 99, [16, 22, 74], ⟨135, true, (44357/100000)⟩⟩, ⟨.polynomial 63, [82, 81, 14], ⟨378, true, (65453/200000)⟩⟩, ⟨.polynomial 95, [4, 71], ⟨59, true, (25789/250000)⟩⟩, ⟨.polynomial 28, [6], ⟨123, true, (362853/1000000)⟩⟩, ⟨.polynomial 29, [5], ⟨145, false, (259959/500000)⟩⟩, ⟨.polynomial 100, [4], ⟨345, false, (55643/100000)⟩⟩]
def state68 : List Endpoint := [⟨345, false, (55643/100000)⟩, ⟨145, false, (259959/500000)⟩, ⟨123, true, (362853/1000000)⟩, ⟨59, true, (25789/250000)⟩, ⟨378, true, (65453/200000)⟩, ⟨135, true, (44357/100000)⟩, ⟨349, true, (50311/100000)⟩, ⟨134, true, (240041/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [75, 93, 96, 30, 14, 2, 66], ⟨137, false, (281937/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [75, 87, 22, 40, 11, 91, 84], ⟨456, true, (67009/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [74, 91, 26, 40, 95, 24, 86], ⟨567, true, (2527/25000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [73, 89, 94, 41, 43, 15, 30], ⟨46, true, (39131/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [74, 90, 95, 42, 98, 11, 37], ⟨146, true, (271967/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [75, 91, 96, 43, 40, 47, 50], ⟨467, true, (103871/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [76, 92, 97, 44, 40, 12, 62], ⟨469, true, (307027/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,9, false⟩, [77, 93, 98, 45, 23, 32, 83], ⟨679, true, (27301/250000)⟩⟩]
def state69 : List Endpoint := [⟨679, true, (27301/250000)⟩, ⟨469, true, (307027/1000000)⟩, ⟨467, true, (103871/500000)⟩, ⟨146, true, (271967/1000000)⟩, ⟨46, true, (39131/200000)⟩, ⟨567, true, (2527/25000)⟩, ⟨456, true, (67009/500000)⟩, ⟨137, false, (281937/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [76, 86, 24, 101, 34, 91, 64], ⟨478, true, (6981/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [57, 3, 96, 98, 21, 59], ⟨36, true, (14097/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [58, 4, 97, 99, 19, 59], ⟨236, true, (114539/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [59, 5, 98, 100, 13, 105, 57], ⟨126, true, (284323/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [60, 6, 99, 101, 19, 40], ⟨136, true, (1451/12500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [61, 7, 100, 102, 19, 38], ⟨369, true, (52289/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [62, 8, 101, 103, 77, 96], ⟨146, false, (116923/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, true⟩, [63, 9, 102, 104, 80, 76, 62], ⟨569, false, (9052/15625)⟩⟩]
def state70 : List Endpoint := [⟨569, false, (9052/15625)⟩, ⟨146, false, (116923/250000)⟩, ⟨369, true, (52289/500000)⟩, ⟨136, true, (1451/12500)⟩, ⟨126, true, (284323/1000000)⟩, ⟨236, true, (114539/1000000)⟩, ⟨36, true, (14097/125000)⟩, ⟨478, true, (6981/62500)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨569, false, (9052/15625)⟩, ⟨146, false, (116923/250000)⟩, ⟨369, true, (52289/500000)⟩, ⟨136, true, (1451/12500)⟩, ⟨126, true, (284323/1000000)⟩, ⟨236, true, (114539/1000000)⟩, ⟨36, true, (14097/125000)⟩, ⟨478, true, (6981/62500)⟩, ⟨679, true, (27301/250000)⟩, ⟨469, true, (307027/1000000)⟩, ⟨467, true, (103871/500000)⟩, ⟨146, true, (271967/1000000)⟩, ⟨46, true, (39131/200000)⟩, ⟨567, true, (2527/25000)⟩, ⟨456, true, (67009/500000)⟩, ⟨137, false, (281937/500000)⟩, ⟨345, false, (55643/100000)⟩, ⟨145, false, (259959/500000)⟩, ⟨123, true, (362853/1000000)⟩, ⟨59, true, (25789/250000)⟩, ⟨378, true, (65453/200000)⟩, ⟨135, true, (44357/100000)⟩, ⟨234, true, (362853/1000000)⟩, ⟨35, true, (506559/1000000)⟩, ⟨34, true, (24817/62500)⟩, ⟨25, true, (356593/1000000)⟩, ⟨13, true, (50901/250000)⟩, ⟨289, true, (381257/1000000)⟩, ⟨568, true, (123433/1000000)⟩, ⟨689, true, (85577/500000)⟩, ⟨168, true, (44513/250000)⟩, ⟨357, true, (127229/1000000)⟩, ⟨235, true, (80163/250000)⟩, ⟨246, true, (155797/1000000)⟩, ⟨379, true, (26123/200000)⟩, ⟨137, true, (223341/1000000)⟩, ⟨47, true, (121043/1000000)⟩, ⟨139, true, (66469/500000)⟩, ⟨125, true, (358677/1000000)⟩, ⟨179, true, (107421/1000000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨457, false, (216291/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 27, 28, 29, 30, 31, 33, 34, 36, 38, 39, 40, 41, 44, 45, 48, 59, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [49, 62, 34, 31, 26, 81, 79], ⟨17, true, (5333/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [18, 65, 67, 69, 25, 24, 27], ⟨37, true, (292401/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [19, 66, 68, 70, 24, 34, 20], ⟨237, true, (335749/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [20, 67, 69, 71, 19, 50], ⟨347, false, (112519/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,9, true⟩, [21, 68, 70, 72, 49, 48], ⟨579, false, (204461/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [5, 13, 67, 18, 43, 9, 81], ⟨127, true, (173793/1000000)⟩⟩, ⟨.polynomial 36, [12, 18, 79], ⟨34, true, (401431/1000000)⟩⟩, ⟨.polynomial 86, [5, 87, 38], ⟨35, true, (51263/100000)⟩⟩]
def state71 : List Endpoint := [⟨35, true, (51263/100000)⟩, ⟨34, true, (401431/1000000)⟩, ⟨127, true, (173793/1000000)⟩, ⟨579, false, (204461/1000000)⟩, ⟨347, false, (112519/200000)⟩, ⟨237, true, (335749/1000000)⟩, ⟨37, true, (292401/1000000)⟩, ⟨17, true, (5333/50000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 70, [13, 41, 81], ⟨234, true, (45417/125000)⟩⟩, ⟨.polynomial 71, [14, 84, 79], ⟨238, true, (300539/1000000)⟩⟩, ⟨.polynomial 37, [87, 4, 74], ⟨125, true, (359793/1000000)⟩⟩, ⟨.polynomial 38, [84, 14, 22], ⟨134, true, (481047/1000000)⟩⟩, ⟨.polynomial 39, [85, 83, 22], ⟨347, true, (196871/500000)⟩⟩, ⟨.polynomial 40, [86, 15, 22], ⟨349, true, (100921/200000)⟩⟩, ⟨.polynomial 101, [17, 84, 44], ⟨138, true, (96783/250000)⟩⟩, ⟨.polynomial 42, [85, 17, 44], ⟨389, true, (92183/250000)⟩⟩]
def state72 : List Endpoint := [⟨389, true, (92183/250000)⟩, ⟨138, true, (96783/250000)⟩, ⟨349, true, (100921/200000)⟩, ⟨347, true, (196871/500000)⟩, ⟨134, true, (481047/1000000)⟩, ⟨125, true, (359793/1000000)⟩, ⟨238, true, (300539/1000000)⟩, ⟨234, true, (45417/125000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 87, [9, 87, 14, 89, 12], ⟨36, true, (57347/500000)⟩⟩, ⟨.polynomial 72, [8, 54, 35, 3, 64], ⟨239, true, (320941/1000000)⟩⟩, ⟨.polynomial 107, [9, 89, 15, 91, 14], ⟨236, true, (57781/500000)⟩⟩, ⟨.polynomial 102, [7, 90, 92, 54, 15], ⟨136, true, (116439/1000000)⟩⟩, ⟨.polynomial 97, [93, 54, 6, 91, 16], ⟨369, true, (21001/200000)⟩⟩, ⟨.polynomial 2, [12, 87, 99, 8, 68], ⟨247, true, (139321/500000)⟩⟩, ⟨.polynomial 46, [13, 63, 100, 8, 69], ⟨249, true, (397823/1000000)⟩⟩, ⟨.polynomial 105, [101, 37, 56, 92, 24], ⟨245, true, (214557/1000000)⟩⟩]
def state73 : List Endpoint := [⟨245, true, (214557/1000000)⟩, ⟨249, true, (397823/1000000)⟩, ⟨247, true, (139321/500000)⟩, ⟨369, true, (21001/200000)⟩, ⟨136, true, (116439/1000000)⟩, ⟨236, true, (57781/500000)⟩, ⟨239, true, (320941/1000000)⟩, ⟨36, true, (57347/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 75, [12, 64, 96, 65, 75], ⟨148, true, (136787/1000000)⟩⟩, ⟨.polynomial 77, [43, 66, 101, 13, 78], ⟨139, true, (133837/1000000)⟩⟩, ⟨.polynomial 78, [11, 67, 0, 1, 73], ⟨189, true, (66389/500000)⟩⟩, ⟨.polynomial 47, [63, 104, 107, 5, 69], ⟨27, true, (34371/200000)⟩⟩, ⟨.polynomial 91, [26, 94, 27, 15, 43], ⟨47, true, (7669/62500)⟩⟩, ⟨.polynomial 49, [16, 93, 60, 95, 71], ⟨137, true, (44801/200000)⟩⟩, ⟨.polynomial 92, [20, 70, 57, 102, 78], ⟨248, true, (138499/1000000)⟩⟩, ⟨.polynomial 98, [51, 50, 91, 23, 15, 111, 88], ⟨379, true, (2063/15625)⟩⟩]
def state74 : List Endpoint := [⟨379, true, (2063/15625)⟩, ⟨248, true, (138499/1000000)⟩, ⟨137, true, (44801/200000)⟩, ⟨47, true, (7669/62500)⟩, ⟨27, true, (34371/200000)⟩, ⟨189, true, (66389/500000)⟩, ⟨139, true, (133837/1000000)⟩, ⟨148, true, (136787/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨379, true, (2063/15625)⟩, ⟨248, true, (138499/1000000)⟩, ⟨137, true, (44801/200000)⟩, ⟨47, true, (7669/62500)⟩, ⟨27, true, (34371/200000)⟩, ⟨189, true, (66389/500000)⟩, ⟨139, true, (133837/1000000)⟩, ⟨245, true, (214557/1000000)⟩, ⟨249, true, (397823/1000000)⟩, ⟨247, true, (139321/500000)⟩, ⟨369, true, (21001/200000)⟩, ⟨136, true, (116439/1000000)⟩, ⟨236, true, (57781/500000)⟩, ⟨239, true, (320941/1000000)⟩, ⟨36, true, (57347/500000)⟩, ⟨389, true, (92183/250000)⟩, ⟨349, true, (100921/200000)⟩, ⟨347, true, (196871/500000)⟩, ⟨134, true, (481047/1000000)⟩, ⟨125, true, (359793/1000000)⟩, ⟨234, true, (45417/125000)⟩, ⟨35, true, (51263/100000)⟩, ⟨127, true, (173793/1000000)⟩, ⟨579, false, (204461/1000000)⟩, ⟨347, false, (112519/200000)⟩, ⟨237, true, (335749/1000000)⟩, ⟨37, true, (292401/1000000)⟩, ⟨146, false, (116923/250000)⟩, ⟨478, true, (6981/62500)⟩, ⟨469, true, (307027/1000000)⟩, ⟨146, true, (271967/1000000)⟩, ⟨46, true, (39131/200000)⟩, ⟨456, true, (67009/500000)⟩, ⟨123, true, (362853/1000000)⟩, ⟨378, true, (65453/200000)⟩, ⟨135, true, (44357/100000)⟩, ⟨25, true, (356593/1000000)⟩, ⟨568, true, (123433/1000000)⟩, ⟨179, true, (107421/1000000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨457, false, (216291/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 26, 27, 28, 29, 30, 33, 39, 41, 43, 44, 46, 50, 52, 53, 57, 60, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 52, [63, 25, 72, 17, 1, 68, 42], ⟨246, true, (156893/1000000)⟩⟩, ⟨.polynomial 80, [36, 0, 20, 71, 34, 33, 28], ⟨235, true, (324321/1000000)⟩⟩, ⟨.polynomial 82, [22, 64, 20, 76, 35, 68, 53], ⟨357, true, (128093/1000000)⟩⟩, ⟨.polynomial 16, [82, 40, 24, 75, 39, 70, 56], ⟨68, true, (613/5000)⟩⟩, ⟨.polynomial 17, [22, 76, 79, 71, 37, 67, 58], ⟨168, true, (1117/6250)⟩⟩, ⟨.polynomial 53, [22, 77, 14, 72, 30, 68, 59], ⟨678, true, (142057/1000000)⟩⟩, ⟨.polynomial 54, [22, 78, 14, 73, 19, 69, 60], ⟨689, true, (86193/500000)⟩⟩, ⟨.polynomial 108, [25, 65, 47, 41, 13, 35, 56], ⟨178, true, (74547/500000)⟩⟩]
def state75 : List Endpoint := [⟨178, true, (74547/500000)⟩, ⟨689, true, (86193/500000)⟩, ⟨678, true, (142057/1000000)⟩, ⟨168, true, (1117/6250)⟩, ⟨68, true, (613/5000)⟩, ⟨357, true, (128093/1000000)⟩, ⟨235, true, (324321/1000000)⟩, ⟨246, true, (156893/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 83, [6, 46, 27, 8, 41, 68, 56], ⟨279, true, (66223/500000)⟩⟩, ⟨.polynomial 57, [29, 14, 84, 24, 42, 48, 54], ⟨289, true, (192309/500000)⟩⟩, ⟨.polynomial 58, [54, 88, 43], ⟨13, true, (206853/1000000)⟩⟩, ⟨.polynomial 20, [15, 88, 85], ⟨25, true, (71571/200000)⟩⟩, ⟨.polynomial 21, [26, 43, 82], ⟨34, true, (403349/1000000)⟩⟩, ⟨.polynomial 93, [39, 90, 10], ⟨35, true, (256747/500000)⟩⟩, ⟨.polynomial 84, [17, 91, 80], ⟨45, true, (9647/31250)⟩⟩, ⟨.polynomial 59, [27, 14, 85], ⟨234, true, (73091/200000)⟩⟩]
def state76 : List Endpoint := [⟨234, true, (73091/200000)⟩, ⟨45, true, (9647/31250)⟩, ⟨35, true, (256747/500000)⟩, ⟨34, true, (403349/1000000)⟩, ⟨25, true, (71571/200000)⟩, ⟨13, true, (206853/1000000)⟩, ⟨289, true, (192309/500000)⟩, ⟨279, true, (66223/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 94, [90, 7, 76], ⟨259, true, (159223/500000)⟩⟩, ⟨.polynomial 61, [87, 28, 47], ⟨134, true, (240703/500000)⟩⟩, ⟨.polynomial 25, [88, 28, 47], ⟨349, true, (63129/125000)⟩⟩, ⟨.polynomial 99, [16, 21, 81], ⟨135, true, (222549/500000)⟩⟩, ⟨.polynomial 63, [88, 87, 14], ⟨378, true, (328057/1000000)⟩⟩, ⟨.polynomial 95, [4, 78], ⟨59, true, (51829/500000)⟩⟩, ⟨.polynomial 28, [6], ⟨123, true, (73091/200000)⟩⟩, ⟨.polynomial 29, [5], ⟨145, false, (259297/500000)⟩⟩]
def state77 : List Endpoint := [⟨145, false, (259297/500000)⟩, ⟨123, true, (73091/200000)⟩, ⟨59, true, (51829/500000)⟩, ⟨378, true, (328057/1000000)⟩, ⟨135, true, (222549/500000)⟩, ⟨349, true, (63129/125000)⟩, ⟨134, true, (240703/500000)⟩, ⟨259, true, (159223/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 100, [4], ⟨345, false, (277451/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [81, 92, 21, 39, 10, 96, 90], ⟨456, true, (2687/20000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [80, 96, 25, 38, 100, 23, 92], ⟨567, true, (50671/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [79, 94, 99, 39, 36, 44, 55], ⟨467, true, (5201/25000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [80, 95, 100, 40, 36, 9, 67], ⟨469, true, (153951/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [81, 96, 101, 41, 51, 31, 21], ⟨167, true, (42617/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,9, false⟩, [82, 97, 102, 42, 21, 30, 88], ⟨679, true, (109839/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [81, 91, 22, 105, 32, 96, 70], ⟨478, true, (55917/500000)⟩⟩]
def state78 : List Endpoint := [⟨478, true, (55917/500000)⟩, ⟨679, true, (109839/1000000)⟩, ⟨167, true, (42617/250000)⟩, ⟨469, true, (153951/500000)⟩, ⟨467, true, (5201/25000)⟩, ⟨567, true, (50671/500000)⟩, ⟨456, true, (2687/20000)⟩, ⟨345, false, (277451/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨478, true, (55917/500000)⟩, ⟨679, true, (109839/1000000)⟩, ⟨167, true, (42617/250000)⟩, ⟨469, true, (153951/500000)⟩, ⟨467, true, (5201/25000)⟩, ⟨567, true, (50671/500000)⟩, ⟨456, true, (2687/20000)⟩, ⟨345, false, (277451/500000)⟩, ⟨145, false, (259297/500000)⟩, ⟨123, true, (73091/200000)⟩, ⟨59, true, (51829/500000)⟩, ⟨378, true, (328057/1000000)⟩, ⟨135, true, (222549/500000)⟩, ⟨349, true, (63129/125000)⟩, ⟨234, true, (73091/200000)⟩, ⟨35, true, (256747/500000)⟩, ⟨34, true, (403349/1000000)⟩, ⟨25, true, (71571/200000)⟩, ⟨13, true, (206853/1000000)⟩, ⟨289, true, (192309/500000)⟩, ⟨689, true, (86193/500000)⟩, ⟨168, true, (1117/6250)⟩, ⟨357, true, (128093/1000000)⟩, ⟨235, true, (324321/1000000)⟩, ⟨246, true, (156893/1000000)⟩, ⟨379, true, (2063/15625)⟩, ⟨47, true, (7669/62500)⟩, ⟨245, true, (214557/1000000)⟩, ⟨125, true, (359793/1000000)⟩, ⟨127, true, (173793/1000000)⟩, ⟨579, false, (204461/1000000)⟩, ⟨347, false, (112519/200000)⟩, ⟨237, true, (335749/1000000)⟩, ⟨179, true, (107421/1000000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨457, false, (216291/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨459, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 19, 20, 21, 22, 25, 27, 29, 30, 31, 32, 35, 39, 51, 54, 55, 56, 57, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 84, 85, 86, 87, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [31, 4, 57, 59, 14, 32], ⟨236, true, (14489/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [32, 5, 58, 60, 10, 64, 30], ⟨126, true, (17881/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [33, 6, 59, 61, 15, 27], ⟨369, true, (10531/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [34, 7, 60, 62, 42, 56], ⟨146, false, (467257/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, true⟩, [35, 8, 61, 63, 45, 42, 34], ⟨569, false, (289501/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [13, 56, 58, 60, 21, 20, 23], ⟨37, true, (297081/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [14, 57, 59, 61, 20, 29, 15], ⟨237, true, (169537/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [15, 58, 60, 62, 14, 46], ⟨347, false, (140479/250000)⟩⟩]
def state79 : List Endpoint := [⟨347, false, (140479/250000)⟩, ⟨237, true, (169537/500000)⟩, ⟨37, true, (297081/1000000)⟩, ⟨569, false, (289501/500000)⟩, ⟨146, false, (467257/1000000)⟩, ⟨369, true, (10531/100000)⟩, ⟨126, true, (17881/62500)⟩, ⟨236, true, (14489/125000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [3, 9, 57, 13, 36, 6, 69], ⟨127, true, (174627/1000000)⟩⟩, ⟨.polynomial 86, [3, 74, 31], ⟨35, true, (259087/500000)⟩⟩, ⟨.polynomial 70, [9, 34, 69], ⟨234, true, (73161/200000)⟩⟩, ⟨.polynomial 71, [10, 71, 67], ⟨238, true, (37739/125000)⟩⟩, ⟨.polynomial 37, [74, 3, 63], ⟨125, true, (360627/1000000)⟩⟩, ⟨.polynomial 39, [72, 70, 17], ⟨347, true, (9851/25000)⟩⟩, ⟨.polynomial 40, [73, 11, 17], ⟨349, true, (126553/250000)⟩⟩, ⟨.polynomial 42, [71, 12, 35], ⟨389, true, (46337/125000)⟩⟩]
def state80 : List Endpoint := [⟨389, true, (46337/125000)⟩, ⟨349, true, (126553/250000)⟩, ⟨347, true, (9851/25000)⟩, ⟨125, true, (360627/1000000)⟩, ⟨238, true, (37739/125000)⟩, ⟨234, true, (73161/200000)⟩, ⟨35, true, (259087/500000)⟩, ⟨127, true, (174627/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 109, [67, 21, 18], ⟨156, true, (36481/100000)⟩⟩, ⟨.polynomial 110, [22, 66, 18], ⟨569, true, (304181/1000000)⟩⟩, ⟨.polynomial 96, [85, 45, 35, 7, 62], ⟨24, true, (200347/1000000)⟩⟩, ⟨.polynomial 107, [8, 76, 12, 78, 11], ⟨236, true, (116661/1000000)⟩⟩, ⟨.polynomial 97, [79, 45, 5, 77, 12], ⟨369, true, (3301/31250)⟩⟩, ⟨.polynomial 2, [10, 74, 84, 7, 60], ⟨247, true, (8723/31250)⟩⟩, ⟨.polynomial 111, [28, 43, 74, 5, 18], ⟨568, true, (30999/250000)⟩⟩, ⟨.polynomial 47, [49, 85, 88, 1, 59], ⟨27, true, (172781/1000000)⟩⟩]
def state81 : List Endpoint := [⟨27, true, (172781/1000000)⟩, ⟨568, true, (30999/250000)⟩, ⟨247, true, (8723/31250)⟩, ⟨369, true, (3301/31250)⟩, ⟨236, true, (116661/1000000)⟩, ⟨24, true, (200347/1000000)⟩, ⟨569, true, (304181/1000000)⟩, ⟨156, true, (36481/100000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨27, true, (172781/1000000)⟩, ⟨568, true, (30999/250000)⟩, ⟨247, true, (8723/31250)⟩, ⟨369, true, (3301/31250)⟩, ⟨236, true, (116661/1000000)⟩, ⟨24, true, (200347/1000000)⟩, ⟨569, true, (304181/1000000)⟩, ⟨389, true, (46337/125000)⟩, ⟨347, true, (9851/25000)⟩, ⟨125, true, (360627/1000000)⟩, ⟨238, true, (37739/125000)⟩, ⟨234, true, (73161/200000)⟩, ⟨35, true, (259087/500000)⟩, ⟨347, false, (140479/250000)⟩, ⟨237, true, (169537/500000)⟩, ⟨146, false, (467257/1000000)⟩, ⟨478, true, (55917/500000)⟩, ⟨167, true, (42617/250000)⟩, ⟨469, true, (153951/500000)⟩, ⟨467, true, (5201/25000)⟩, ⟨456, true, (2687/20000)⟩, ⟨123, true, (73091/200000)⟩, ⟨59, true, (51829/500000)⟩, ⟨378, true, (328057/1000000)⟩, ⟨135, true, (222549/500000)⟩, ⟨25, true, (71571/200000)⟩, ⟨289, true, (192309/500000)⟩, ⟨179, true, (107421/1000000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨378, false, (51451/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨389, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 16, 17, 20, 24, 26, 27, 28, 30, 33, 34, 35, 36, 41, 43, 57, 58, 59, 61, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 92, [10, 28, 26, 47, 32], ⟨248, true, (2787/20000)⟩⟩, ⟨.polynomial 98, [24, 23, 39, 13, 8, 54, 38], ⟨379, true, (13311/100000)⟩⟩, ⟨.polynomial 52, [44, 16, 51, 10, 1, 48, 32], ⟨246, true, (157701/1000000)⟩⟩, ⟨.polynomial 80, [27, 0, 12, 51, 24, 23, 18], ⟨235, true, (163539/500000)⟩⟩, ⟨.polynomial 112, [15, 21, 55, 50, 25, 23, 35], ⟨267, true, (123341/500000)⟩⟩, ⟨.polynomial 16, [60, 6, 17, 54, 30, 50, 40], ⟨68, true, (123511/1000000)⟩⟩, ⟨.polynomial 53, [14, 55, 8, 51, 20, 48, 42], ⟨678, true, (142637/1000000)⟩⟩, ⟨.polynomial 83, [3, 34, 16, 5, 28, 47, 40], ⟨279, true, (133629/1000000)⟩⟩]
def state82 : List Endpoint := [⟨279, true, (133629/1000000)⟩, ⟨678, true, (142637/1000000)⟩, ⟨68, true, (123511/1000000)⟩, ⟨267, true, (123341/500000)⟩, ⟨235, true, (163539/500000)⟩, ⟨246, true, (157701/1000000)⟩, ⟨379, true, (13311/100000)⟩, ⟨248, true, (2787/20000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 59, [12, 5, 56], ⟨234, true, (183681/500000)⟩⟩, ⟨.polynomial 60, [13, 58, 54], ⟨238, true, (302661/1000000)⟩⟩, ⟨.polynomial 94, [60, 2, 50], ⟨259, true, (319629/1000000)⟩⟩, ⟨.polynomial 25, [59, 14, 29], ⟨349, true, (253267/500000)⟩⟩, ⟨.polynomial 63, [58, 57, 5], ⟨378, true, (328637/1000000)⟩⟩, ⟨.polynomial 28, [4], ⟨123, true, (183681/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [48, 59, 63, 18, 16, 22, 30], ⟨467, true, (208289/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,9, false⟩, [49, 60, 64, 19, 7, 13, 53], ⟨679, true, (27581/250000)⟩⟩]
def state83 : List Endpoint := [⟨679, true, (27581/250000)⟩, ⟨467, true, (208289/1000000)⟩, ⟨123, true, (183681/500000)⟩, ⟨378, true, (328637/1000000)⟩, ⟨349, true, (253267/500000)⟩, ⟨259, true, (319629/1000000)⟩, ⟨238, true, (302661/1000000)⟩, ⟨234, true, (183681/500000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨679, true, (27581/250000)⟩, ⟨467, true, (208289/1000000)⟩, ⟨123, true, (183681/500000)⟩, ⟨378, true, (328637/1000000)⟩, ⟨349, true, (253267/500000)⟩, ⟨259, true, (319629/1000000)⟩, ⟨238, true, (302661/1000000)⟩, ⟨234, true, (183681/500000)⟩, ⟨279, true, (133629/1000000)⟩, ⟨68, true, (123511/1000000)⟩, ⟨267, true, (123341/500000)⟩, ⟨246, true, (157701/1000000)⟩, ⟨379, true, (13311/100000)⟩, ⟨248, true, (2787/20000)⟩, ⟨27, true, (172781/1000000)⟩, ⟨24, true, (200347/1000000)⟩, ⟨569, true, (304181/1000000)⟩, ⟨347, true, (9851/25000)⟩, ⟨347, false, (140479/250000)⟩, ⟨237, true, (169537/500000)⟩, ⟨149, true, (1/5)⟩, ⟨134, false, (721/1000)⟩, ⟨789, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 21, 22, 24, 29, 30, 45, 47, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 68, 69, 70, 71] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [18, 1, 29, 31, 36, 15, 14], ⟨26, true, (12397/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [19, 2, 30, 32, 8, 20], ⟨236, true, (58459/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,4, true⟩, [20, 3, 31, 33, 20], ⟨346, false, (260627/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [21, 4, 32, 34, 24, 30], ⟨146, false, (9339/20000)⟩⟩]
def state84 : List Endpoint := [⟨146, false, (9339/20000)⟩, ⟨346, false, (260627/1000000)⟩, ⟨236, true, (58459/500000)⟩, ⟨26, true, (12397/100000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-302661/1000000),[])]
def factor1 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-183681/500000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-183681/500000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-2787/20000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-319629/1000000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-253267/500000),[])]
def factor7 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor8 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor9 : Polynomial := [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12]), ((-279/1000),[])]
def factor10 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-1/5),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-58459/500000),[])]
def factor13 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-304181/1000000),[])]
def factor15 : Polynomial := [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3]), ((260627/1000000),[])]
def factor16 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-328637/1000000),[])]
def factor17 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-9851/25000),[])]
def factor19 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-123341/500000),[])]
def factor20 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-27581/250000),[])]
def factor21 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-13311/100000),[])]
def factor22 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-123511/1000000),[])]
def factor25 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-157701/1000000),[])]
def factor26 : Polynomial := [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-133629/1000000),[])]
def factor28 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5]),(-1,[3])]
def factor30 : Polynomial := [(1,[2]),(-1,[4])]
def factor31 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[4]),(-1,[3])]
def factor38 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation39
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation39
def factor39 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation40
def rel : Relation := Relation.quad (3,4,5,9) [6, 7] false
end CoordinateRelation40
def factor40 : Polynomial := [((32/125),[]), (-1,[3, 4]), (1,[2, 3]), (1,[4, 13]), (-1,[2, 13]), (-1,[12])]
namespace CoordinateRelation41
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation41
def factor41 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]
namespace CoordinateRelation42
def rel : Relation := Relation.quad (4,5,9,8) [7] false
end CoordinateRelation42
def factor42 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (-1,[10, 13]), (1,[3, 10]), (1,[11, 12]), (-1,[11])]
namespace CoordinateRelation43
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation43
def factor43 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
namespace CoordinateRelation44
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation44
def factor44 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
namespace CoordinateRelation45
def terms : SignedPoly := earSupportTerms (1,0,2,6,4) true (277729/250000)
end CoordinateRelation45
def factor45 : Polynomial := [((-321983/500000),[5]), ((321983/500000),[0]), ((277729/250000),[5, 6]), ((-277729/250000),[0, 6])]
def factor46 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor47 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor48 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state84, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨238, true, (302661/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((302661/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (183681/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((183681/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (183681/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((183681/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (2787/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((2787/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (319629/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((319629/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨349, true, (253267/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((253267/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨589, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,8,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (1/5)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((1/5):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨236, true, (58459/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((58459/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (304181/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((304181/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, false, (260627/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,6)) ≤ (((260627/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (328637/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((328637/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (9851/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((9851/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (123341/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((123341/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (27581/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((27581/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (13311/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((13311/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (123511/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((123511/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (157701/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((157701/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (133629/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((133629/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation39.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation39.rel.index facts true).getD [] = (CoordinateRelation39.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation39.rel.terms) hs (by decide +kernel) hr
    unfold factor39
    norm_num [CoordinateRelation39.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,4,5,9) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation40.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation40.rel.index facts true).getD [] = (CoordinateRelation40.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation40.rel.terms) hs (by decide +kernel) hr
    unfold factor40
    norm_num [CoordinateRelation40.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation41.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation41.rel.index facts true).getD [] = (CoordinateRelation41.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation41.rel.terms) hs (by decide +kernel) hr
    unfold factor41
    norm_num [CoordinateRelation41.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,9,8) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation42.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation42.rel.index facts true).getD [] = (CoordinateRelation42.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation42.rel.terms) hs (by decide +kernel) hr
    unfold factor42
    norm_num [CoordinateRelation42.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation43.terms (by simpa [CoordinateRelation43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation43.terms) hs (by decide +kernel) hr
    unfold factor43
    norm_num [CoordinateRelation43.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation44.terms (by simpa [CoordinateRelation44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation44.terms) hs (by decide +kernel) hr
    unfold factor44
    norm_num [CoordinateRelation44.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 1 0 2 6 4 true (3049/10000) (44/125) (3971/10000) (277729/250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (1,0,2) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨12, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,6) true (44/125) (12397/100000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨26, true, (12397/100000)⟩) (by decide +kernel)))
      (square_floor hs (2,6,4) true (3971/10000) (157701/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨246, true, (157701/1000000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation45.terms) hs (by decide +kernel) hr
    have hU := hb (⟨146, false, (9339/20000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,6)) ≤ (((9339/20000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,4,1)) :=
      Bracket.read_sound (b := (0,4,1)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,4,1)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor45
    norm_num [CoordinateRelation45.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor47
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor48
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((140369/1000000),(38791/100000)), ((35961/250000),(38031/250000)), ((195677/250000),(197747/250000)), ((16679/25000),(7869/10000)), ((16679/25000),(197747/250000)), ((16679/25000),(7869/10000)), ((579671/1000000),(197747/250000)), ((171807/1000000),(9183/25000)), ((128567/500000),(16963/31250)), ((33219/50000),(866437/1000000)), ((916251/1000000),1), ((467687/1000000),(118437/250000)), ((35961/250000),(3642/15625)), ((173613/200000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(17533/50000)), ((32467/50000),(220/251)), ((560931/1000000),(220/251)), ((221567/500000),(220/251)), ((7623/15625),(220/251)), ((26611/100000),(220/251)), ((31/251),(309651/500000)), ((7419/50000),(77039/100000)), ((258709/500000),(220/251)), ((684437/1000000),1), ((200973/500000),(31657/55000)), ((31/251),(516207/1000000)), ((611627/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,false,(17533/50000)⟩, ⟨0,2,true,(32467/50000)⟩, ⟨0,11,true,(200973/500000)⟩, ⟨1,3,true,(7623/15625)⟩, ⟨2,5,true,(7623/15625)⟩, ⟨3,3,true,(560931/1000000)⟩, ⟨3,10,true,(684437/1000000)⟩, ⟨4,4,true,(221567/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmmp.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(17533/50000)), ((32467/50000),(32161/40000)), ((16679/25000),(52931/62500)), ((221567/500000),(409903/500000)), ((7623/15625),(220/251)), ((26611/100000),(220/251)), ((31/251),(309651/500000)), ((7419/50000),(77039/100000)), ((258709/500000),(220/251)), ((916251/1000000),1), ((200973/500000),(31657/55000)), ((31/251),(47031/100000)), ((142003/200000),1)]
def cutGroup1 : List Cut := [⟨5,2,false,(32161/40000)⟩, ⟨5,3,true,(16679/25000)⟩, ⟨5,10,true,(916251/1000000)⟩, ⟨6,12,false,(235751/500000)⟩, ⟨7,3,false,(52931/62500)⟩, ⟨8,4,false,(409903/500000)⟩, ⟨9,12,false,(47031/100000)⟩, ⟨10,13,true,(142003/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(31657/55000)), ((31/251),(17533/50000)), ((32467/50000),(32161/40000)), ((16679/25000),(52931/62500)), ((221567/500000),(409903/500000)), ((7623/15625),(866437/1000000)), ((34899/100000),(197747/250000)), ((171807/1000000),(563147/1000000)), ((7419/50000),(612359/1000000)), ((258709/500000),(866437/1000000)), ((916251/1000000),1), ((200973/500000),(31657/55000)), ((31/251),(113131/250000)), ((142003/200000),1)]
def cutGroup2 : List Cut := [⟨11,5,false,(866437/1000000)⟩, ⟨12,7,true,(171807/1000000)⟩, ⟨13,6,false,(197747/250000)⟩, ⟨14,7,false,(563147/1000000)⟩, ⟨14,12,false,(113131/250000)⟩, ⟨15,6,true,(34899/100000)⟩, ⟨16,8,false,(612359/1000000)⟩, ⟨17,9,false,(866437/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(31657/55000)), ((31/251),(17533/50000)), ((32467/50000),(32161/40000)), ((16679/25000),(52931/62500)), ((221567/500000),(409903/500000)), ((7623/15625),(866437/1000000)), ((206573/500000),(197747/250000)), ((171807/1000000),(452071/1000000)), ((50959/200000),(16963/31250)), ((609747/1000000),(866437/1000000)), ((916251/1000000),1), ((200973/500000),(31657/55000)), ((31/251),(87269/200000)), ((142003/200000),1)]
def cutGroup3 : List Cut := [⟨18,8,false,(16963/31250)⟩, ⟨19,6,true,(206573/500000)⟩, ⟨20,12,false,(219939/500000)⟩, ⟨21,8,true,(161057/1000000)⟩, ⟨21,12,false,(87269/200000)⟩, ⟨22,9,true,(609747/1000000)⟩, ⟨23,8,true,(50959/200000)⟩, ⟨24,7,false,(452071/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((6833/50000),(31657/55000)), ((31/251),(17533/50000)), ((32467/50000),(32161/40000)), ((16679/25000),(52931/62500)), ((221567/500000),(32161/40000)), ((16679/25000),(866437/1000000)), ((52171/100000),(197747/250000)), ((171807/1000000),(9183/25000)), ((128567/500000),(16963/31250)), ((33219/50000),(866437/1000000)), ((916251/1000000),1), ((200973/500000),(31657/55000)), ((31/251),(87269/200000)), ((142003/200000),1)]
def cutGroup4 : List Cut := [⟨25,6,true,(60941/125000)⟩, ⟨26,6,true,(52171/100000)⟩, ⟨26,7,false,(9183/25000)⟩, ⟨27,8,true,(128567/500000)⟩, ⟨28,9,true,(33219/50000)⟩, ⟨29,5,true,(16679/25000)⟩, ⟨30,4,false,(32161/40000)⟩, ⟨31,0,true,(6833/50000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((6833/50000),(529703/1000000)), ((128451/1000000),(17533/50000)), ((32467/50000),(197747/250000)), ((16679/25000),(197747/250000)), ((16679/25000),(197747/250000)), ((16679/25000),(860671/1000000)), ((52171/100000),(197747/250000)), ((171807/1000000),(9183/25000)), ((128567/500000),(16963/31250)), ((33219/50000),(866437/1000000)), ((916251/1000000),1), ((200973/500000),(31657/55000)), ((128451/1000000),(87269/200000)), ((142003/200000),1)]
def cutGroup5 : List Cut := [⟨32,2,false,(197747/250000)⟩, ⟨33,4,false,(197747/250000)⟩, ⟨34,5,false,(860671/1000000)⟩, ⟨35,12,true,(128451/1000000)⟩, ⟨36,1,true,(128451/1000000)⟩, ⟨37,3,false,(197747/250000)⟩, ⟨37,4,true,(16679/25000)⟩, ⟨38,0,false,(529703/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((6833/50000),(529703/1000000)), ((128451/1000000),(65229/200000)), ((16679/25000),(197747/250000)), ((16679/25000),(7869/10000)), ((16679/25000),(197747/250000)), ((16679/25000),(7869/10000)), ((52171/100000),(197747/250000)), ((171807/1000000),(9183/25000)), ((128567/500000),(16963/31250)), ((33219/50000),(866437/1000000)), ((916251/1000000),1), ((200973/500000),(118437/250000)), ((128451/1000000),(3642/15625)), ((173613/200000),1)]
def cutGroup6 : List Cut := [⟨39,1,false,(65229/200000)⟩, ⟨40,12,false,(303147/1000000)⟩, ⟨41,5,false,(7869/10000)⟩, ⟨41,13,true,(173613/200000)⟩, ⟨42,11,false,(118437/250000)⟩, ⟨42,12,false,(3642/15625)⟩, ⟨43,3,false,(7869/10000)⟩, ⟨44,2,true,(16679/25000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((140369/1000000),(38791/100000)), ((35961/250000),(38031/250000)), ((195677/250000),(197747/250000)), ((16679/25000),(7869/10000)), ((16679/25000),(197747/250000)), ((16679/25000),(7869/10000)), ((579671/1000000),(197747/250000)), ((171807/1000000),(9183/25000)), ((128567/500000),(16963/31250)), ((33219/50000),(866437/1000000)), ((916251/1000000),1), ((200973/500000),(118437/250000)), ((35961/250000),(3642/15625)), ((173613/200000),1)]
def cutGroup7 : List Cut := [⟨45,6,true,(579671/1000000)⟩, ⟨46,0,true,(140369/1000000)⟩, ⟨47,0,false,(501751/1000000)⟩, ⟨47,1,true,(35961/250000)⟩, ⟨48,0,false,(38791/100000)⟩, ⟨48,12,true,(35961/250000)⟩, ⟨0,1,false,(38031/250000)⟩, ⟨0,2,true,(195677/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨0,11,true,(467687/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state84, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state84, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor5.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor5 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRpmmmp.Stage0.terminalBox.Holds (coords a h b c e f X))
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
  have hr := clauses_hold p hbox hs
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
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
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
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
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
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  exact coordinate_false p hbox hs hstate84


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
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

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmmpmpp
