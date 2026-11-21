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

/-! The scalar contradiction of the CR/FS route Rpmmmpmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmmpmmp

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

def facts : List SFact := [Bracket.fact (8,9,7) false, Bracket.fact (3,5,7) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,9,0) true, Bracket.fact (5,6,2) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (7,2,4) true, Bracket.fact (7,2,9) false, Bracket.fact (6,2,1) false, Bracket.fact (6,2,9) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (6,0,4) false, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) false, Bracket.fact (2,6,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRpmmmp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) false :: Bracket.fact (2,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) true hBPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb10 := (Bracket.fact (7,2,9) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,2,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (6,0,4) false) :: tb2
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central false, .hull 4, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central false, .hull 3, .hull 4, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩]) ht2 (by rfl)
  let tb18 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,2,4) true) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 6, false, false⟩, ⟨4, .central false, .hull 2, .hull 5, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht10 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 2 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (8,5,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (3,5,7) true
    change 0 < sarea (W 3) (W 5) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (3,5,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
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

def seeds : List Endpoint := [⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨156, false, (48400/63001)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (332981149811/605000000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (5,1,6) true (48400/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((48400/63001))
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
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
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
    cap_seed hs (2,5,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,2,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,8) 6
def clause : Clause := [[(1,[238]), (-1,[236]), (-1,[368]), (-1,[268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (-1,[124, 347]), (1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,2,1,6,9⟩
def clause : Clause := [[(-1,[125, 569]), (-1,[256, 159]), (1,[259, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 4 2 3 6 8
def clause : Clause := [[(-1,[236, 48]), (-1,[368, 24]), (-1,[268, 34]), (1,[238, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 4 5 1 6 9
def clause : Clause := [[(1,[156, 249]), (-1,[169, 245]), (-1,[569, 124]), (-1,[159, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 5 3 4 1 7
def clause : Clause := [[(-1,[134, 257]), (-1,[147, 235]), (1,[137, 245]), (-1,[347, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 6 2 4 1 7
def clause : Clause := [[(-1,[124, 367]), (-1,[147, 236]), (-1,[127, 346]), (1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 4 5 2 3 6 8
def clause : Clause := [[(-1,[236, 458]), (-1,[368, 245]), (-1,[268, 345]), (1,[238, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 1 2 3 6 8
def clause : Clause := [[(-1,[236, 148]), (-1,[368, 124]), (-1,[268, 134]), (1,[238, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 1 2 3 7 8
def clause : Clause := [[(-1,[237, 148]), (-1,[378, 124]), (1,[278, 134]), (-1,[238, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 1 2 3 8 9
def clause : Clause := [[(-1,[238, 149]), (-1,[389, 124]), (1,[289, 134]), (-1,[239, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 1 2 5 6 7
def clause : Clause := [[(-1,[256, 147]), (-1,[567, 124]), (1,[267, 145]), (-1,[257, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(-1,[257, 149]), (-1,[579, 124]), (1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 7 2 3 6 8
def clause : Clause := [[(-1,[236, 478]), (-1,[368, 247]), (-1,[268, 347]), (1,[238, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 9 2 3 6 8
def clause : Clause := [[(-1,[236, 489]), (-1,[368, 249]), (-1,[268, 349]), (1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 5 6 2 4 1 9
def clause : Clause := [[(-1,[124, 569]), (-1,[149, 256]), (-1,[129, 456]), (1,[249, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 8 2 3 4 1
def clause : Clause := [[(1,[234, 168]), (-1,[134, 268]), (-1,[124, 368]), (-1,[123, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(-1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(1,[256]), (-1,[267]), (-1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.supportPent (2,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := earSupportTerms (5,4,8,3,2) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := earSupportTerms (2,3,4,9,1) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,5,6) 7
def clause : Clause := [[(1,[256]), (-1,[257]), (-1,[567]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨3,2,6,7,8⟩
def clause : Clause := [[(1,[236, 378]), (-1,[237, 368]), (-1,[238, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨4,2,1,6,8⟩
def clause : Clause := [[(-1,[124, 468]), (-1,[246, 148]), (1,[248, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨7,2,3,4,5⟩
def clause : Clause := [[(1,[237, 457]), (-1,[247, 357]), (-1,[257, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 2 5 3 7 8 9
def clause : Clause := [[(-1,[378, 259]), (-1,[789, 235]), (-1,[389, 257]), (1,[379, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 3 7 2 4 6 8
def clause : Clause := [[(1,[246, 378]), (-1,[468, 237]), (-1,[268, 347]), (-1,[248, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 6 8 2 3 4 7
def clause : Clause := [[(1,[234, 678]), (-1,[347, 268]), (-1,[247, 368]), (-1,[237, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 6 8 2 3 4 9
def clause : Clause := [[(1,[234, 689]), (-1,[349, 268]), (-1,[249, 368]), (-1,[239, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (1,[135, 279]), (-1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 8 9 2 3 4 1
def clause : Clause := [[(-1,[234, 189]), (1,[134, 289]), (-1,[124, 389]), (-1,[123, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [[(1,[23]), (1,[13]), (-1,[12]), (-1,[123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (2,3,6,8)
def clause : Clause := [[(-1,[236]), (-1,[268]), (1,[238]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (3,6,7,8)
def clause : Clause := [[(-1,[367]), (1,[378]), (-1,[368]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.quad (3,4,5,9) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.quad (4,5,9,1) [7] false
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.quad (4,5,9,8) [7] false
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.supportPent (3,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.supportPent (4,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨2,3,5,1,7⟩
def clause : Clause := [[(1,[235, 127]), (-1,[123, 257]), (-1,[237, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (1,[36, 347]), (-1,[37, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨4,0,3,8,9⟩
def clause : Clause := [[(-1,[34, 489]), (1,[48, 349]), (-1,[49, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨4,2,3,1,9⟩
def clause : Clause := [[(-1,[234, 149]), (-1,[124, 349]), (1,[249, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨4,2,5,6,8⟩
def clause : Clause := [[(-1,[245, 468]), (-1,[246, 458]), (1,[248, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨4,3,1,8,9⟩
def clause : Clause := [[(-1,[134, 489]), (-1,[348, 149]), (1,[349, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 7 8 3 4 1 9
def clause : Clause := [[(-1,[134, 789]), (-1,[149, 378]), (-1,[139, 478]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(1,[236]), (1,[267]), (-1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def terms : SignedPoly := earSupportTerms (3,5,1,0,2) true (1585081/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C90

namespace C91
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨3,2,4,6,7⟩
def clause : Clause := [[(-1,[234, 367]), (1,[236, 347]), (-1,[237, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨3,4,6,7,9⟩
def clause : Clause := [[(-1,[346, 379]), (1,[347, 369]), (-1,[349, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨5,2,1,6,7⟩
def clause : Clause := [[(-1,[125, 567]), (1,[256, 157]), (-1,[257, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [[(1,[23]), (1,[35]), (-1,[25]), (-1,[235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨3,2,5,1,9⟩
def clause : Clause := [[(-1,[235, 139]), (-1,[123, 359]), (1,[239, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨7,2,3,5,8⟩
def clause : Clause := [[(1,[237, 578]), (-1,[257, 378]), (-1,[278, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 4 6 2 3 1 7
def clause : Clause := [[(-1,[123, 467]), (-1,[137, 246]), (-1,[127, 346]), (1,[237, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 6 8 2 3 4 5
def clause : Clause := [[(1,[234, 568]), (-1,[345, 268]), (-1,[245, 368]), (-1,[235, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 6 8 2 3 1 7
def clause : Clause := [[(-1,[123, 678]), (-1,[137, 268]), (-1,[127, 368]), (1,[237, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 6 8 3 4 1 7
def clause : Clause := [[(1,[134, 678]), (-1,[147, 368]), (-1,[137, 468]), (-1,[347, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (2,4,5,9)
def clause : Clause := [[(-1,[245]), (-1,[259]), (1,[249]), (1,[459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨2,3,4,5,1⟩
def clause : Clause := [[(-1,[234, 125]), (1,[235, 124]), (-1,[123, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨2,3,5,1,8⟩
def clause : Clause := [[(1,[235, 128]), (-1,[123, 258]), (-1,[238, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨3,2,4,1,7⟩
def clause : Clause := [[(-1,[234, 137]), (-1,[123, 347]), (1,[237, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (-1,[14, 347]), (1,[47, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨4,0,5,6,8⟩
def clause : Clause := [[(-1,[45, 468]), (-1,[46, 458]), (1,[48, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 2 6 3 4 1 7
def clause : Clause := [[(1,[134, 267]), (-1,[147, 236]), (-1,[137, 246]), (-1,[347, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 2 7 3 5 1 9
def clause : Clause := [[(1,[135, 279]), (-1,[159, 237]), (-1,[139, 257]), (-1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 2 8 3 4 1 9
def clause : Clause := [[(1,[134, 289]), (-1,[149, 238]), (-1,[139, 248]), (-1,[349, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 3 6 2 7 8 9
def clause : Clause := [[(1,[278, 369]), (-1,[789, 236]), (-1,[289, 367]), (-1,[279, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 3 7 2 5 1 9
def clause : Clause := [[(-1,[125, 379]), (-1,[159, 237]), (-1,[129, 357]), (1,[259, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(-1,[123]), (1,[126]), (1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [[(1,[135]), (-1,[139]), (-1,[359]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.supportPent (2,1,9,7,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨2,3,5,1,6⟩
def clause : Clause := [[(1,[235, 126]), (-1,[123, 256]), (-1,[236, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨3,2,4,5,7⟩
def clause : Clause := [[(1,[234, 357]), (-1,[235, 347]), (1,[237, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨3,2,5,7,8⟩
def clause : Clause := [[(-1,[235, 378]), (1,[237, 358]), (1,[238, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨3,2,1,6,7⟩
def clause : Clause := [[(-1,[123, 367]), (-1,[236, 137]), (1,[237, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨3,2,1,7,8⟩
def clause : Clause := [[(-1,[123, 378]), (1,[237, 138]), (-1,[238, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨3,2,1,7,9⟩
def clause : Clause := [[(-1,[123, 379]), (-1,[237, 139]), (1,[239, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨3,4,1,6,8⟩
def clause : Clause := [[(1,[134, 368]), (-1,[346, 138]), (-1,[348, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨4,2,6,7,8⟩
def clause : Clause := [[(-1,[246, 478]), (-1,[247, 468]), (1,[248, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (1,[124, 137]), (-1,[127, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨1,2,6,7,9⟩
def clause : Clause := [[(-1,[126, 179]), (1,[127, 169]), (-1,[129, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨1,3,7,8,9⟩
def clause : Clause := [[(1,[137, 189]), (-1,[138, 179]), (-1,[139, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨6,2,3,1,7⟩
def clause : Clause := [[(-1,[236, 167]), (-1,[126, 367]), (1,[267, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨6,2,3,1,8⟩
def clause : Clause := [[(1,[236, 168]), (-1,[126, 368]), (-1,[268, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(-1,[246, 169]), (-1,[126, 469]), (1,[269, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.plucker ⟨6,2,4,8,9⟩
def clause : Clause := [[(1,[246, 689]), (-1,[268, 469]), (-1,[269, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨6,3,4,1,8⟩
def clause : Clause := [[(-1,[346, 168]), (-1,[136, 468]), (1,[368, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨7,2,3,4,1⟩
def clause : Clause := [[(-1,[237, 147]), (1,[247, 137]), (-1,[127, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨7,2,3,1,6⟩
def clause : Clause := [[(-1,[237, 167]), (-1,[127, 367]), (1,[267, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨7,2,3,1,8⟩
def clause : Clause := [[(-1,[237, 178]), (-1,[127, 378]), (1,[278, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.plucker ⟨7,2,3,1,9⟩
def clause : Clause := [[(-1,[237, 179]), (-1,[127, 379]), (1,[279, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.plucker ⟨7,2,4,5,6⟩
def clause : Clause := [[(-1,[247, 567]), (-1,[257, 467]), (1,[267, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.plucker ⟨7,2,5,6,8⟩
def clause : Clause := [[(-1,[257, 678]), (1,[267, 578]), (-1,[278, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.plucker ⟨7,2,5,6,9⟩
def clause : Clause := [[(-1,[257, 679]), (1,[267, 579]), (-1,[279, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.plucker ⟨7,3,1,8,9⟩
def clause : Clause := [[(-1,[137, 789]), (-1,[378, 179]), (1,[379, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.plucker ⟨8,2,3,1,6⟩
def clause : Clause := [[(1,[238, 168]), (-1,[128, 368]), (-1,[268, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.plucker ⟨8,2,3,6,7⟩
def clause : Clause := [[(1,[238, 678]), (-1,[268, 378]), (-1,[278, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.plucker ⟨8,3,1,7,9⟩
def clause : Clause := [[(-1,[138, 789]), (-1,[378, 189]), (1,[389, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.plucker ⟨8,4,1,6,9⟩
def clause : Clause := [[(1,[148, 689]), (-1,[468, 189]), (-1,[489, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.six 2 3 5 7 8 9
def clause : Clause := [[(-1,[578, 239]), (-1,[789, 235]), (1,[589, 237]), (-1,[579, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.six 2 5 3 1 7 8
def clause : Clause := [[(1,[137, 258]), (-1,[178, 235]), (-1,[378, 125]), (-1,[138, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.six 2 6 3 1 7 8
def clause : Clause := [[(-1,[137, 268]), (-1,[178, 236]), (-1,[378, 126]), (1,[138, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.six 2 6 3 1 7 9
def clause : Clause := [[(1,[137, 269]), (-1,[179, 236]), (-1,[379, 126]), (-1,[139, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.six 2 6 3 7 8 9
def clause : Clause := [[(-1,[378, 269]), (-1,[789, 236]), (1,[389, 267]), (-1,[379, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.six 2 7 3 4 8 9
def clause : Clause := [[(-1,[348, 279]), (-1,[489, 237]), (-1,[389, 247]), (1,[349, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.six 2 8 3 4 1 7
def clause : Clause := [[(1,[134, 278]), (-1,[147, 238]), (-1,[137, 248]), (-1,[347, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.six 2 8 3 4 6 7
def clause : Clause := [[(-1,[346, 278]), (1,[467, 238]), (-1,[367, 248]), (-1,[347, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.six 2 9 3 1 7 8
def clause : Clause := [[(1,[137, 289]), (-1,[178, 239]), (-1,[378, 129]), (-1,[138, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.six 2 9 1 6 7 8
def clause : Clause := [[(1,[167, 289]), (-1,[678, 129]), (-1,[178, 269]), (-1,[168, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.six 3 4 2 6 8 9
def clause : Clause := [[(-1,[268, 349]), (1,[689, 234]), (-1,[289, 346]), (-1,[269, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.six 3 4 1 6 7 8
def clause : Clause := [[(-1,[167, 348]), (1,[678, 134]), (-1,[178, 346]), (-1,[168, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.six 3 5 1 7 8 9
def clause : Clause := [[(1,[178, 359]), (-1,[789, 135]), (-1,[189, 357]), (-1,[179, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.six 3 1 2 5 8 9
def clause : Clause := [[(-1,[258, 139]), (-1,[589, 123]), (1,[289, 135]), (-1,[259, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.six 3 7 2 1 8 9
def clause : Clause := [[(-1,[128, 379]), (-1,[189, 237]), (1,[289, 137]), (-1,[129, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.six 3 7 4 1 6 8
def clause : Clause := [[(1,[146, 378]), (-1,[168, 347]), (-1,[468, 137]), (-1,[148, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.six 4 6 2 3 5 1
def clause : Clause := [[(1,[235, 146]), (-1,[135, 246]), (-1,[125, 346]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.six 4 6 2 3 5 9
def clause : Clause := [[(1,[235, 469]), (-1,[359, 246]), (-1,[259, 346]), (-1,[239, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.six 4 6 2 3 1 9
def clause : Clause := [[(-1,[123, 469]), (-1,[139, 246]), (-1,[129, 346]), (1,[239, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.six 4 6 3 1 7 9
def clause : Clause := [[(1,[137, 469]), (-1,[179, 346]), (-1,[379, 146]), (-1,[139, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C174

namespace C175
def rel : Relation := Relation.six 4 6 1 7 8 9
def clause : Clause := [[(1,[178, 469]), (-1,[789, 146]), (-1,[189, 467]), (-1,[179, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C175

namespace C176
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(-1,[235, 147]), (1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C176

namespace C177
def rel : Relation := Relation.six 5 1 2 3 8 9
def clause : Clause := [[(-1,[238, 159]), (-1,[389, 125]), (1,[289, 135]), (-1,[239, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C177

namespace C178
def rel : Relation := Relation.six 5 1 6 7 8 9
def clause : Clause := [[(-1,[678, 159]), (-1,[789, 156]), (-1,[689, 157]), (1,[679, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C178

namespace C179
def rel : Relation := Relation.six 5 7 2 3 1 9
def clause : Clause := [[(-1,[123, 579]), (-1,[139, 257]), (-1,[129, 357]), (1,[239, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C179

namespace C180
def rel : Relation := Relation.six 1 7 2 3 8 9
def clause : Clause := [[(-1,[238, 179]), (-1,[389, 127]), (1,[289, 137]), (-1,[239, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C180

namespace C181
def rel : Relation := Relation.six 6 7 2 3 8 9
def clause : Clause := [[(-1,[238, 679]), (1,[389, 267]), (-1,[289, 367]), (-1,[239, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C181

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause, C176.clause, C177.clause, C178.clause, C179.clause, C180.clause, C181.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmp.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C34.terms (by simpa [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C35.terms (by
      have h := p.upper_area.1
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C36.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C37.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C38.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 5 4 8 3 2 false (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 3 4 9 1 true (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,9) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (3,4,5,9) [6, 7] true (by decide +kernel),
    quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel),
    quad_cost_clause p.domain hs (4,5,9,8) [7] false (by decide +kernel),
    support_pent_clause p.domain hs (3,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C78.terms (by
      have h := p.upper_area.2
      norm_num [C78.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 3 5 1 0 2 true (651/1000) (38/125) (38/125) (1585081/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (3,5,1) true (651/1000) (23343/55000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,1,9,7,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel false (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel false (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel false (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel false (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel true (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel true (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel true (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel true (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel false (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel true (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel false (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel false (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel true (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel false (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel false (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel true (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel false (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel false (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel false (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel true (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel true (by decide) (by decide +kernel)),
    (by rw [← C175.index_eq]; exact equation_clause hs C175.rel true (by decide) (by decide +kernel)),
    (by rw [← C176.index_eq]; exact equation_clause hs C176.rel false (by decide) (by decide +kernel)),
    (by rw [← C177.index_eq]; exact equation_clause hs C177.rel true (by decide) (by decide +kernel)),
    (by rw [← C178.index_eq]; exact equation_clause hs C178.rel false (by decide) (by decide +kernel)),
    (by rw [← C179.index_eq]; exact equation_clause hs C179.rel true (by decide) (by decide +kernel)),
    (by rw [← C180.index_eq]; exact equation_clause hs C180.rel false (by decide) (by decide +kernel)),
    (by rw [← C181.index_eq]; exact equation_clause hs C181.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [17, 55, 45], ⟨237, false, (566989/1000000)⟩⟩, ⟨.polynomial 1, [17, 54, 43], ⟨236, false, (247407/1000000)⟩⟩, ⟨.polynomial 2, [16, 57, 39], ⟨247, false, (63/125)⟩⟩, ⟨.polynomial 3, [81, 62, 78, 68, 23], ⟨123, true, (11851/125000)⟩⟩, ⟨.polynomial 4, [69, 39, 63, 53, 13], ⟨247, true, (164701/1000000)⟩⟩, ⟨.polynomial 5, [56, 41, 53, 43, 15], ⟨148, true, (22731/200000)⟩⟩, ⟨.polynomial 6, [63, 33, 62, 35, 8], ⟨259, true, (7813/62500)⟩⟩, ⟨.polynomial 7, [66, 37, 64, 42, 10], ⟨127, true, (54583/500000)⟩⟩]
def state0 : List Endpoint := [⟨127, true, (54583/500000)⟩, ⟨259, true, (7813/62500)⟩, ⟨148, true, (22731/200000)⟩, ⟨247, true, (164701/1000000)⟩, ⟨123, true, (11851/125000)⟩, ⟨247, false, (63/125)⟩, ⟨236, false, (247407/1000000)⟩, ⟨237, false, (566989/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [71, 77, 50, 85, 61, 82, 24], ⟨46, true, (1143/10000)⟩⟩, ⟨.polynomial 9, [33, 69, 36, 68, 38, 67, 11], ⟨249, true, (199167/1000000)⟩⟩, ⟨.polynomial 10, [61, 65, 45, 74, 59, 67, 24], ⟨137, true, (49097/250000)⟩⟩, ⟨.polynomial 11, [70, 54, 46, 74, 3, 61, 8], ⟨136, true, (115619/1000000)⟩⟩, ⟨.polynomial 12, [75, 48, 54, 72, 65, 64, 28], ⟨456, true, (4253/40000)⟩⟩, ⟨.polynomial 13, [77, 48, 58, 72, 68, 64, 16], ⟨237, true, (18223/100000)⟩⟩, ⟨.polynomial 14, [77, 8, 56, 73, 67, 65, 30], ⟨146, true, (20653/100000)⟩⟩, ⟨.polynomial 15, [1, 9, 55, 74, 77, 50, 24], ⟨278, true, (188331/1000000)⟩⟩]
def state1 : List Endpoint := [⟨278, true, (188331/1000000)⟩, ⟨146, true, (20653/100000)⟩, ⟨237, true, (18223/100000)⟩, ⟨456, true, (4253/40000)⟩, ⟨136, true, (115619/1000000)⟩, ⟨137, true, (49097/250000)⟩, ⟨249, true, (199167/1000000)⟩, ⟨46, true, (1143/10000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [78, 50, 55, 75, 77, 10, 25], ⟨289, true, (4419/25000)⟩⟩, ⟨.polynomial 17, [73, 52, 45, 76, 72, 2, 20], ⟨267, true, (5881/40000)⟩⟩, ⟨.polynomial 18, [73, 52, 43, 77, 11, 53, 21], ⟨279, true, (519/5000)⟩⟩, ⟨.polynomial 19, [82, 51, 61, 14, 72, 68, 35], ⟨467, true, (28791/250000)⟩⟩, ⟨.polynomial 20, [83, 51, 62, 10, 73, 67, 36], ⟨469, true, (383/3125)⟩⟩, ⟨.polynomial 21, [61, 50, 42, 67, 60, 51, 22], ⟨379, true, (54427/500000)⟩⟩, ⟨.polynomial 22, [81, 49, 56, 78, 76, 9, 24], ⟨249, true, (10039/50000)⟩⟩, ⟨.polynomial 23, [74, 76, 82, 65, 19, 56, 41], ⟨168, true, (13297/100000)⟩⟩]
def state2 : List Endpoint := [⟨168, true, (13297/100000)⟩, ⟨249, true, (10039/50000)⟩, ⟨379, true, (54427/500000)⟩, ⟨469, true, (383/3125)⟩, ⟨467, true, (28791/250000)⟩, ⟨279, true, (519/5000)⟩, ⟨267, true, (5881/40000)⟩, ⟨289, true, (4419/25000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [70, 45, 53, 64, 68, 50, 29], ⟨178, true, (98363/1000000)⟩⟩, ⟨.polynomial 25, [97, 16, 75], ⟨34, true, (3003/10000)⟩⟩, ⟨.polynomial 26, [12, 81, 71], ⟨235, true, (36823/100000)⟩⟩, ⟨.polynomial 26, [44, 13, 82], ⟨357, false, (477759/1000000)⟩⟩, ⟨.polynomial 27, [23, 83, 65], ⟨245, true, (350701/1000000)⟩⟩, ⟨.polynomial 28, [84, 11, 57], ⟨256, true, (13321/40000)⟩⟩, ⟨.polynomial 29, [85, 14, 56], ⟨258, true, (374331/1000000)⟩⟩, ⟨.polynomial 30, [81, 74, 11], ⟨347, true, (75291/250000)⟩⟩]
def state3 : List Endpoint := [⟨347, true, (75291/250000)⟩, ⟨258, true, (374331/1000000)⟩, ⟨256, true, (13321/40000)⟩, ⟨245, true, (350701/1000000)⟩, ⟨357, false, (477759/1000000)⟩, ⟨235, true, (36823/100000)⟩, ⟨34, true, (3003/10000)⟩, ⟨178, true, (98363/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [82, 73, 11], ⟨349, true, (3857/12500)⟩⟩, ⟨.polynomial 32, [3, 47], ⟨246, true, (27101/250000)⟩⟩, ⟨.polynomial 33, [74, 6], ⟨358, true, (74351/500000)⟩⟩, ⟨.polynomial 34, [100], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 35, [74], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 36, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 37, [], ⟨458, false, (249/1000)⟩⟩, ⟨.polynomial 38, [], ⟨459, false, (249/1000)⟩⟩]
def state4 : List Endpoint := [⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨358, true, (74351/500000)⟩, ⟨246, true, (27101/250000)⟩, ⟨349, true, (3857/12500)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [], ⟨159, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,5, false⟩, [59, 91, 7, 104, 58, 55], ⟨256, false, (79751/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,8, true⟩, [59, 87, 97, 28, 58, 48], ⟨378, false, (243467/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [59, 85, 96, 106, 120, 17, 112], ⟨46, true, (76001/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [60, 86, 97, 107, 103, 95, 38], ⟨146, true, (247021/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [61, 87, 98, 108, 40, 13, 77], ⟨467, true, (153053/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [62, 88, 99, 109, 23, 13, 77], ⟨469, true, (81191/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,8, true⟩, [63, 89, 100, 110, 16, 12], ⟨568, true, (14029/125000)⟩⟩]
def state5 : List Endpoint := [⟨568, true, (14029/125000)⟩, ⟨469, true, (81191/500000)⟩, ⟨467, true, (153053/1000000)⟩, ⟨146, true, (247021/1000000)⟩, ⟨46, true, (76001/500000)⟩, ⟨378, false, (243467/500000)⟩, ⟨256, false, (79751/125000)⟩, ⟨159, false, (249/1000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨568, true, (14029/125000)⟩, ⟨469, true, (81191/500000)⟩, ⟨467, true, (153053/1000000)⟩, ⟨146, true, (247021/1000000)⟩, ⟨46, true, (76001/500000)⟩, ⟨378, false, (243467/500000)⟩, ⟨256, false, (79751/125000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨246, true, (27101/250000)⟩, ⟨256, true, (13321/40000)⟩, ⟨245, true, (350701/1000000)⟩, ⟨235, true, (36823/100000)⟩, ⟨178, true, (98363/1000000)⟩, ⟨168, true, (13297/100000)⟩, ⟨379, true, (54427/500000)⟩, ⟨279, true, (519/5000)⟩, ⟨267, true, (5881/40000)⟩, ⟨289, true, (4419/25000)⟩, ⟨136, true, (115619/1000000)⟩, ⟨137, true, (49097/250000)⟩, ⟨127, true, (54583/500000)⟩, ⟨148, true, (22731/200000)⟩, ⟨247, true, (164701/1000000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨237, false, (566989/1000000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (332981149811/605000000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 18, 19, 21, 23, 24, 26, 29, 30, 31, 36, 37, 40, 42, 43, 46, 47, 48, 51, 52, 53, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 73, 74, 76, 77, 78, 79, 81, 83, 84, 85, 86, 87, 89, 90, 91, 93, 96, 98, 101, 102, 103, 105, 107, 110, 111, 113, 114, 115, 116, 118, 119, 120, 121, 123, 124, 125, 126] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [42, 62, 67, 73, 25, 24, 17], ⟨167, true, (24343/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,9, false⟩, [43, 63, 68, 74, 21, 20, 47], ⟨679, true, (98719/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 8,9, false⟩, [44, 64, 69, 75, 24, 62], ⟨689, true, (24449/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 2,1, true⟩, [43, 61, 72, 30, 74, 73], ⟨127, true, (117169/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,4, true⟩, [44, 62, 73, 31, 48, 40], ⟨347, false, (550887/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 2,4, true⟩, [11, 56, 26, 74, 45, 18], ⟨247, false, (236521/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, false⟩, [17, 9, 29, 72, 49, 46, 76], ⟨256, false, (306679/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, true⟩, [18, 10, 30, 73, 41, 38], ⟨156, false, (44699/62500)⟩⟩]
def state6 : List Endpoint := [⟨156, false, (44699/62500)⟩, ⟨256, false, (306679/500000)⟩, ⟨247, false, (236521/500000)⟩, ⟨347, false, (550887/1000000)⟩, ⟨127, true, (117169/1000000)⟩, ⟨689, true, (24449/250000)⟩, ⟨679, true, (98719/1000000)⟩, ⟨167, true, (24343/200000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [3, 10, 71, 74, 20, 79, 4], ⟨126, true, (213999/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [4, 11, 72, 75, 20, 65], ⟨146, false, (57733/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [43, 59, 29, 74, 22, 80, 78], ⟨127, true, (34711/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [42, 64, 67, 69, 85, 27, 23], ⟨237, true, (293417/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [43, 65, 68, 70, 25, 26, 3], ⟨267, true, (80879/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,9, true⟩, [44, 66, 69, 71, 21, 20], ⟨579, false, (3262/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [45, 67, 70, 72, 69, 14, 32], ⟨678, true, (20513/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [7, 14, 66, 68, 72, 41, 70], ⟨478, true, (19137/200000)⟩⟩]
def state7 : List Endpoint := [⟨478, true, (19137/200000)⟩, ⟨678, true, (20513/200000)⟩, ⟨579, false, (3262/15625)⟩, ⟨267, true, (80879/500000)⟩, ⟨237, true, (293417/1000000)⟩, ⟨127, true, (34711/250000)⟩, ⟨146, false, (57733/125000)⟩, ⟨126, true, (213999/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 4,5, true⟩, [46, 62, 65, 66, 25, 24], ⟨457, false, (216291/1000000)⟩⟩, ⟨.polynomial 40, [32, 60], ⟨345, true, (146071/1000000)⟩⟩, ⟨.polynomial 41, [30, 56], ⟨239, true, (97989/500000)⟩⟩, ⟨.polynomial 42, [90, 57], ⟨249, true, (15213/62500)⟩⟩, ⟨.polynomial 43, [100, 24, 86], ⟨34, true, (169001/500000)⟩⟩, ⟨.polynomial 44, [94, 34, 87], ⟨234, true, (73601/250000)⟩⟩, ⟨.polynomial 0, [10, 91, 86], ⟨235, true, (479417/1000000)⟩⟩, ⟨.polynomial 45, [92, 10, 74], ⟨256, true, (173879/500000)⟩⟩]
def state8 : List Endpoint := [⟨256, true, (173879/500000)⟩, ⟨235, true, (479417/1000000)⟩, ⟨234, true, (73601/250000)⟩, ⟨34, true, (169001/500000)⟩, ⟨249, true, (15213/62500)⟩, ⟨239, true, (97989/500000)⟩, ⟨345, true, (146071/1000000)⟩, ⟨457, false, (216291/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [90, 47, 27], ⟨134, true, (11391/25000)⟩⟩, ⟨.polynomial 47, [91, 88, 27], ⟨347, true, (339053/1000000)⟩⟩, ⟨.polynomial 48, [92, 87, 27], ⟨349, true, (174191/500000)⟩⟩, ⟨.polynomial 49, [90, 89, 12], ⟨378, true, (57713/200000)⟩⟩, ⟨.polynomial 50, [90, 89, 25], ⟨389, true, (70949/250000)⟩⟩, ⟨.polynomial 51, [80, 78, 27], ⟨569, true, (284719/1000000)⟩⟩, ⟨.polynomial 52, [18, 92, 102, 93, 35], ⟨236, true, (54663/500000)⟩⟩, ⟨.polynomial 53, [10, 88, 110, 96, 67], ⟨48, true, (24923/250000)⟩⟩]
def state9 : List Endpoint := [⟨48, true, (24923/250000)⟩, ⟨236, true, (54663/500000)⟩, ⟨569, true, (284719/1000000)⟩, ⟨389, true, (70949/250000)⟩, ⟨378, true, (57713/200000)⟩, ⟨349, true, (174191/500000)⟩, ⟨347, true, (339053/1000000)⟩, ⟨134, true, (11391/25000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨48, true, (24923/250000)⟩, ⟨236, true, (54663/500000)⟩, ⟨569, true, (284719/1000000)⟩, ⟨389, true, (70949/250000)⟩, ⟨378, true, (57713/200000)⟩, ⟨349, true, (174191/500000)⟩, ⟨347, true, (339053/1000000)⟩, ⟨134, true, (11391/25000)⟩, ⟨256, true, (173879/500000)⟩, ⟨235, true, (479417/1000000)⟩, ⟨234, true, (73601/250000)⟩, ⟨34, true, (169001/500000)⟩, ⟨249, true, (15213/62500)⟩, ⟨239, true, (97989/500000)⟩, ⟨345, true, (146071/1000000)⟩, ⟨457, false, (216291/1000000)⟩, ⟨478, true, (19137/200000)⟩, ⟨579, false, (3262/15625)⟩, ⟨237, true, (293417/1000000)⟩, ⟨127, true, (34711/250000)⟩, ⟨146, false, (57733/125000)⟩, ⟨156, false, (44699/62500)⟩, ⟨256, false, (306679/500000)⟩, ⟨247, false, (236521/500000)⟩, ⟨467, true, (153053/1000000)⟩, ⟨146, true, (247021/1000000)⟩, ⟨378, false, (243467/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨246, true, (27101/250000)⟩, ⟨148, true, (22731/200000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨237, false, (566989/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 24, 25, 26, 34, 35, 37, 39, 40, 42, 43, 44, 45, 58, 60, 61, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 107, 108, 109, 110, 113, 114, 115, 116, 117] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 4, [10, 58, 71, 6, 30], ⟨247, true, (118779/500000)⟩⟩, ⟨.polynomial 54, [72, 58, 33, 34, 21], ⟨248, true, (22427/200000)⟩⟩, ⟨.polynomial 5, [9, 61, 67, 62, 42], ⟨148, true, (118699/1000000)⟩⟩, ⟨.polynomial 6, [73, 5, 11, 57, 24], ⟨259, true, (9077/62500)⟩⟩, ⟨.polynomial 55, [3, 68, 73, 10, 39], ⟨457, true, (47289/500000)⟩⟩, ⟨.polynomial 10, [12, 74, 63, 14, 11, 75, 48], ⟨137, true, (249473/1000000)⟩⟩, ⟨.polynomial 56, [10, 2, 55, 15, 9, 75, 48], ⟨379, true, (134497/1000000)⟩⟩, ⟨.polynomial 57, [32, 76, 31, 77, 65, 15, 50], ⟨167, true, (13589/100000)⟩⟩]
def state10 : List Endpoint := [⟨167, true, (13589/100000)⟩, ⟨379, true, (134497/1000000)⟩, ⟨137, true, (249473/1000000)⟩, ⟨457, true, (47289/500000)⟩, ⟨259, true, (9077/62500)⟩, ⟨148, true, (118699/1000000)⟩, ⟨248, true, (22427/200000)⟩, ⟨247, true, (118779/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 11, [79, 71, 66, 9, 27, 74, 31], ⟨136, true, (13223/100000)⟩⟩, ⟨.polynomial 58, [66, 27, 76, 15, 7, 72, 35], ⟨246, true, (35553/250000)⟩⟩, ⟨.polynomial 59, [20, 2, 81, 73, 41, 34, 40], ⟨267, true, (84729/500000)⟩⟩, ⟨.polynomial 60, [17, 78, 10, 73, 29, 68, 58], ⟨678, true, (30649/250000)⟩⟩, ⟨.polynomial 61, [17, 79, 24, 74, 25, 69, 59], ⟨689, true, (22201/200000)⟩⟩, ⟨.polynomial 62, [22, 64, 83, 6, 44, 65, 51], ⟨279, true, (5951/50000)⟩⟩, ⟨.polynomial 63, [24, 64, 85, 17, 45, 70, 44], ⟨289, true, (241019/1000000)⟩⟩, ⟨.polynomial 64, [44, 92, 46], ⟨13, true, (123/1000)⟩⟩]
def state11 : List Endpoint := [⟨13, true, (123/1000)⟩, ⟨289, true, (241019/1000000)⟩, ⟨279, true, (5951/50000)⟩, ⟨689, true, (22201/200000)⟩, ⟨678, true, (30649/250000)⟩, ⟨267, true, (84729/500000)⟩, ⟨246, true, (35553/250000)⟩, ⟨136, true, (13223/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 65, [91, 89, 11], ⟨45, true, (140289/500000)⟩⟩, ⟨.polynomial 66, [18, 7, 83], ⟨234, true, (172269/500000)⟩⟩, ⟨.polynomial 67, [19, 85, 80], ⟨238, true, (147663/500000)⟩⟩, ⟨.polynomial 27, [18, 88, 14], ⟨245, true, (26571/62500)⟩⟩, ⟨.polynomial 28, [89, 9, 73], ⟨256, true, (177729/500000)⟩⟩, ⟨.polynomial 68, [87, 12, 46], ⟨134, true, (472251/1000000)⟩⟩, ⟨.polynomial 69, [86, 16, 77], ⟨135, true, (435473/1000000)⟩⟩, ⟨.polynomial 70, [86, 85, 11], ⟨378, true, (77149/250000)⟩⟩]
def state12 : List Endpoint := [⟨378, true, (77149/250000)⟩, ⟨135, true, (435473/1000000)⟩, ⟨134, true, (472251/1000000)⟩, ⟨256, true, (177729/500000)⟩, ⟨245, true, (26571/62500)⟩, ⟨238, true, (147663/500000)⟩, ⟨234, true, (172269/500000)⟩, ⟨45, true, (140289/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 71, [86, 85, 11], ⟨389, true, (59401/200000)⟩⟩, ⟨.polynomial 72, [20, 83, 80], ⟨145, true, (140289/500000)⟩⟩, ⟨.polynomial 73, [54], ⟨349, true, (99/200)⟩⟩, ⟨.polynomial 74, [55], ⟨149, true, (1/5)⟩⟩, ⟨.polynomial 75, [56], ⟨489, true, (1/5)⟩⟩, ⟨.polynomial 76, [47, 58], ⟨37, true, (110999/500000)⟩⟩, ⟨.polynomial 77, [13, 58], ⟨49, true, (53071/250000)⟩⟩, ⟨.polynomial 34, [13], ⟨123, true, (172269/500000)⟩⟩]
def state13 : List Endpoint := [⟨123, true, (172269/500000)⟩, ⟨49, true, (53071/250000)⟩, ⟨37, true, (110999/500000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨349, true, (99/200)⟩, ⟨145, true, (140289/500000)⟩, ⟨389, true, (59401/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨123, true, (172269/500000)⟩, ⟨49, true, (53071/250000)⟩, ⟨37, true, (110999/500000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨349, true, (99/200)⟩, ⟨145, true, (140289/500000)⟩, ⟨389, true, (59401/200000)⟩, ⟨378, true, (77149/250000)⟩, ⟨135, true, (435473/1000000)⟩, ⟨134, true, (472251/1000000)⟩, ⟨256, true, (177729/500000)⟩, ⟨245, true, (26571/62500)⟩, ⟨238, true, (147663/500000)⟩, ⟨234, true, (172269/500000)⟩, ⟨13, true, (123/1000)⟩, ⟨289, true, (241019/1000000)⟩, ⟨279, true, (5951/50000)⟩, ⟨678, true, (30649/250000)⟩, ⟨267, true, (84729/500000)⟩, ⟨246, true, (35553/250000)⟩, ⟨136, true, (13223/100000)⟩, ⟨379, true, (134497/1000000)⟩, ⟨457, true, (47289/500000)⟩, ⟨148, true, (118699/1000000)⟩, ⟨247, true, (118779/500000)⟩, ⟨48, true, (24923/250000)⟩, ⟨236, true, (54663/500000)⟩, ⟨347, true, (339053/1000000)⟩, ⟨235, true, (479417/1000000)⟩, ⟨34, true, (169001/500000)⟩, ⟨345, true, (146071/1000000)⟩, ⟨457, false, (216291/1000000)⟩, ⟨478, true, (19137/200000)⟩, ⟨579, false, (3262/15625)⟩, ⟨237, true, (293417/1000000)⟩, ⟨256, false, (306679/500000)⟩, ⟨378, false, (243467/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 23, 25, 27, 29, 31, 32, 33, 38, 41, 43, 46, 47, 48, 49, 50, 54, 58, 59, 60, 61, 66, 68, 69, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 84, 85, 86, 87, 89, 90, 91, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 35, [6], ⟨134, false, (359711/500000)⟩⟩, ⟨.polynomial 35, [11], ⟨145, false, (527749/1000000)⟩⟩, ⟨.polynomial 78, [33], ⟨135, false, (853929/1000000)⟩⟩, ⟨.polynomial 78, [12], ⟨345, false, (564527/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [56, 27, 76, 78, 75, 8, 60], ⟨179, true, (107421/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [54, 66, 71, 32, 83, 35, 31], ⟨46, true, (163913/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [55, 67, 72, 33, 76, 16, 30], ⟨146, true, (65041/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [56, 68, 73, 34, 32, 35, 40], ⟨467, true, (178349/1000000)⟩⟩]
def state14 : List Endpoint := [⟨467, true, (178349/1000000)⟩, ⟨146, true, (65041/250000)⟩, ⟨46, true, (163913/1000000)⟩, ⟨179, true, (107421/1000000)⟩, ⟨345, false, (564527/1000000)⟩, ⟨135, false, (853929/1000000)⟩, ⟨145, false, (527749/1000000)⟩, ⟨134, false, (359711/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 7,9, false⟩, [57, 69, 74, 35, 25, 30, 61], ⟨679, true, (107487/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 8,9, false⟩, [58, 70, 75, 36, 25, 16], ⟨689, true, (14431/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 2,1, true⟩, [57, 33, 78, 35, 80, 79], ⟨127, true, (28739/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,4, true⟩, [58, 34, 79, 36, 62, 7], ⟨347, false, (67271/125000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 2,3, true⟩, [48, 67, 31, 80, 62, 53], ⟨237, false, (562159/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 2,4, true⟩, [49, 68, 32, 81, 60, 33], ⟨247, false, (114799/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, false⟩, [13, 7, 35, 79, 64, 61, 83], ⟨256, false, (611597/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, true⟩, [14, 8, 36, 80, 12, 13], ⟨156, false, (68359/100000)⟩⟩]
def state15 : List Endpoint := [⟨156, false, (68359/100000)⟩, ⟨256, false, (611597/1000000)⟩, ⟨247, false, (114799/250000)⟩, ⟨237, false, (562159/1000000)⟩, ⟨347, false, (67271/125000)⟩, ⟨127, true, (28739/200000)⟩, ⟨689, true, (14431/125000)⟩, ⟨679, true, (107487/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [4, 8, 78, 81, 46, 18], ⟨36, true, (24193/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [5, 9, 79, 82, 17, 87, 6], ⟨126, true, (51753/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [6, 10, 80, 83, 23, 40], ⟨369, true, (54391/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [7, 11, 81, 84, 15, 51], ⟨456, false, (203397/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, true⟩, [8, 12, 82, 85, 63, 59, 54], ⟨569, false, (571849/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,3, false⟩, [58, 39, 82, 83, 56, 34], ⟨236, true, (28111/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [20, 79, 81, 45, 36, 51, 22], ⟨237, true, (184153/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [21, 80, 82, 46, 43, 34, 5], ⟨267, true, (200677/1000000)⟩⟩]
def state16 : List Endpoint := [⟨267, true, (200677/1000000)⟩, ⟨237, true, (184153/500000)⟩, ⟨236, true, (28111/250000)⟩, ⟨569, false, (571849/1000000)⟩, ⟨456, false, (203397/500000)⟩, ⟨369, true, (54391/500000)⟩, ⟨126, true, (51753/200000)⟩, ⟨36, true, (24193/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 5,9, true⟩, [22, 81, 83, 47, 63, 62], ⟨579, false, (102561/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [4, 16, 79, 80, 85, 83, 28], ⟨478, true, (110401/1000000)⟩⟩, ⟨.polynomial 40, [38, 76], ⟨345, true, (88537/500000)⟩⟩, ⟨.polynomial 43, [10, 21, 92], ⟨34, true, (70737/200000)⟩⟩, ⟨.polynomial 44, [6, 48, 93], ⟨234, true, (43457/125000)⟩⟩, ⟨.polynomial 0, [6, 97, 92], ⟨235, true, (277153/500000)⟩⟩, ⟨.polynomial 1, [8, 96, 91], ⟨238, true, (74611/250000)⟩⟩, ⟨.polynomial 45, [99, 7, 86], ⟨256, true, (386677/1000000)⟩⟩]
def state17 : List Endpoint := [⟨256, true, (386677/1000000)⟩, ⟨238, true, (74611/250000)⟩, ⟨235, true, (277153/500000)⟩, ⟨234, true, (43457/125000)⟩, ⟨34, true, (70737/200000)⟩, ⟨345, true, (88537/500000)⟩, ⟨478, true, (110401/1000000)⟩, ⟨579, false, (102561/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨256, true, (386677/1000000)⟩, ⟨238, true, (74611/250000)⟩, ⟨235, true, (277153/500000)⟩, ⟨234, true, (43457/125000)⟩, ⟨34, true, (70737/200000)⟩, ⟨345, true, (88537/500000)⟩, ⟨478, true, (110401/1000000)⟩, ⟨579, false, (102561/500000)⟩, ⟨237, true, (184153/500000)⟩, ⟨456, false, (203397/500000)⟩, ⟨369, true, (54391/500000)⟩, ⟨156, false, (68359/100000)⟩, ⟨256, false, (611597/1000000)⟩, ⟨247, false, (114799/250000)⟩, ⟨237, false, (562159/1000000)⟩, ⟨347, false, (67271/125000)⟩, ⟨689, true, (14431/125000)⟩, ⟨679, true, (107487/1000000)⟩, ⟨467, true, (178349/1000000)⟩, ⟨146, true, (65041/250000)⟩, ⟨46, true, (163913/1000000)⟩, ⟨179, true, (107421/1000000)⟩, ⟨135, false, (853929/1000000)⟩, ⟨134, false, (359711/500000)⟩, ⟨123, true, (172269/500000)⟩, ⟨49, true, (53071/250000)⟩, ⟨37, true, (110999/500000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨349, true, (99/200)⟩, ⟨378, true, (77149/250000)⟩, ⟨245, true, (26571/62500)⟩, ⟨13, true, (123/1000)⟩, ⟨246, true, (35553/250000)⟩, ⟨136, true, (13223/100000)⟩, ⟨457, false, (216291/1000000)⟩, ⟨378, false, (243467/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 13, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 31, 32, 33, 34, 35, 36, 37, 40, 44, 47, 52, 53, 64, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 46, [64, 34, 19], ⟨134, true, (242697/500000)⟩⟩, ⟨.polynomial 47, [65, 62, 19], ⟨347, true, (364349/1000000)⟩⟩, ⟨.polynomial 50, [62, 12, 18], ⟨389, true, (31723/100000)⟩⟩, ⟨.polynomial 51, [57, 56, 20], ⟨569, true, (293487/1000000)⟩⟩, ⟨.polynomial 79, [28, 71, 12, 72, 53], ⟨127, true, (16543/100000)⟩⟩, ⟨.polynomial 80, [9, 66, 31, 69, 20], ⟨36, true, (49741/500000)⟩⟩, ⟨.polynomial 52, [14, 66, 7, 67, 42], ⟨236, true, (127343/1000000)⟩⟩, ⟨.polynomial 81, [11, 34, 32, 70, 50], ⟨48, true, (107799/1000000)⟩⟩]
def state18 : List Endpoint := [⟨48, true, (107799/1000000)⟩, ⟨236, true, (127343/1000000)⟩, ⟨36, true, (49741/500000)⟩, ⟨127, true, (16543/100000)⟩, ⟨569, true, (293487/1000000)⟩, ⟨389, true, (31723/100000)⟩, ⟨347, true, (364349/1000000)⟩, ⟨134, true, (242697/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 4, [11, 66, 77, 6, 31], ⟨247, true, (129943/500000)⟩⟩, ⟨.polynomial 4, [22, 32, 12, 67, 7], ⟨124, false, (817963/1000000)⟩⟩, ⟨.polynomial 82, [13, 38, 79, 39, 33], ⟨249, true, (38867/100000)⟩⟩, ⟨.polynomial 83, [42, 68, 44, 70, 20], ⟨248, true, (25941/200000)⟩⟩, ⟨.polynomial 84, [11, 39, 75, 40, 55], ⟨148, true, (68911/500000)⟩⟩, ⟨.polynomial 6, [81, 9, 13, 68, 24], ⟨259, true, (80231/500000)⟩⟩, ⟨.polynomial 85, [38, 42, 80, 13, 4], ⟨139, true, (13943/100000)⟩⟩, ⟨.polynomial 55, [6, 77, 82, 13, 29], ⟨457, true, (103269/1000000)⟩⟩]
def state19 : List Endpoint := [⟨457, true, (103269/1000000)⟩, ⟨139, true, (13943/100000)⟩, ⟨259, true, (80231/500000)⟩, ⟨148, true, (68911/500000)⟩, ⟨248, true, (25941/200000)⟩, ⟨249, true, (38867/100000)⟩, ⟨124, false, (817963/1000000)⟩, ⟨247, true, (129943/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 10, [15, 83, 74, 18, 14, 84, 62], ⟨137, true, (272787/1000000)⟩⟩, ⟨.polynomial 56, [47, 3, 69, 19, 14, 84, 62], ⟨379, true, (31113/200000)⟩⟩, ⟨.polynomial 11, [87, 79, 76, 11, 13, 82, 31], ⟨136, true, (145251/1000000)⟩⟩, ⟨.polynomial 58, [76, 27, 84, 17, 7, 80, 55], ⟨246, true, (82351/500000)⟩⟩, ⟨.polynomial 86, [93, 78, 92, 18, 52, 4, 42], ⟨47, true, (50389/500000)⟩⟩, ⟨.polynomial 23, [20, 86, 90, 81, 45, 78, 71], ⟨168, true, (11047/62500)⟩⟩, ⟨.polynomial 60, [20, 87, 13, 82, 30, 79, 72], ⟨678, true, (6993/50000)⟩⟩, ⟨.polynomial 87, [51, 83, 8, 80, 52, 1, 46], ⟨689, true, (41373/250000)⟩⟩]
def state20 : List Endpoint := [⟨689, true, (41373/250000)⟩, ⟨678, true, (6993/50000)⟩, ⟨168, true, (11047/62500)⟩, ⟨47, true, (50389/500000)⟩, ⟨246, true, (82351/500000)⟩, ⟨136, true, (145251/1000000)⟩, ⟨379, true, (31113/200000)⟩, ⟨137, true, (272787/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 88, [23, 76, 52, 54, 9, 30, 67], ⟨178, true, (18207/125000)⟩⟩, ⟨.polynomial 62, [27, 46, 93, 7, 49, 78, 47], ⟨279, true, (76509/500000)⟩⟩, ⟨.polynomial 64, [65, 100, 50], ⟨13, true, (94269/500000)⟩⟩, ⟨.polynomial 25, [21, 47, 91], ⟨34, true, (71279/200000)⟩⟩, ⟨.polynomial 65, [7, 99, 12], ⟨45, true, (297047/1000000)⟩⟩, ⟨.polynomial 66, [22, 9, 93], ⟨234, true, (77009/200000)⟩⟩, ⟨.polynomial 89, [70, 38, 91], ⟨267, true, (213899/1000000)⟩⟩, ⟨.polynomial 27, [22, 98, 15], ⟨245, true, (91231/200000)⟩⟩]
def state21 : List Endpoint := [⟨245, true, (91231/200000)⟩, ⟨267, true, (213899/1000000)⟩, ⟨234, true, (77009/200000)⟩, ⟨45, true, (297047/1000000)⟩, ⟨34, true, (71279/200000)⟩, ⟨13, true, (94269/500000)⟩, ⟨279, true, (76509/500000)⟩, ⟨178, true, (18207/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨245, true, (91231/200000)⟩, ⟨267, true, (213899/1000000)⟩, ⟨234, true, (77009/200000)⟩, ⟨45, true, (297047/1000000)⟩, ⟨34, true, (71279/200000)⟩, ⟨13, true, (94269/500000)⟩, ⟨279, true, (76509/500000)⟩, ⟨178, true, (18207/125000)⟩, ⟨689, true, (41373/250000)⟩, ⟨678, true, (6993/50000)⟩, ⟨246, true, (82351/500000)⟩, ⟨136, true, (145251/1000000)⟩, ⟨379, true, (31113/200000)⟩, ⟨137, true, (272787/1000000)⟩, ⟨457, true, (103269/1000000)⟩, ⟨148, true, (68911/500000)⟩, ⟨249, true, (38867/100000)⟩, ⟨247, true, (129943/500000)⟩, ⟨48, true, (107799/1000000)⟩, ⟨236, true, (127343/1000000)⟩, ⟨347, true, (364349/1000000)⟩, ⟨235, true, (277153/500000)⟩, ⟨345, true, (88537/500000)⟩, ⟨478, true, (110401/1000000)⟩, ⟨579, false, (102561/500000)⟩, ⟨237, true, (184153/500000)⟩, ⟨256, false, (611597/1000000)⟩, ⟨146, true, (65041/250000)⟩, ⟨179, true, (107421/1000000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨349, true, (99/200)⟩, ⟨457, false, (216291/1000000)⟩, ⟨378, false, (243467/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 19, 21, 23, 24, 25, 30, 34, 37, 38, 39, 40, 44, 51, 53, 59, 60, 61, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 28, [64, 1, 51], ⟨256, true, (399899/1000000)⟩⟩, ⟨.polynomial 68, [62, 12, 28], ⟨134, true, (99683/200000)⟩⟩, ⟨.polynomial 69, [61, 15, 55], ⟨135, true, (458787/1000000)⟩⟩, ⟨.polynomial 70, [61, 60, 12], ⟨378, true, (16293/50000)⟩⟩, ⟨.polynomial 72, [18, 59, 57], ⟨145, true, (289269/1000000)⟩⟩, ⟨.polynomial 76, [30, 41], ⟨37, true, (278659/1000000)⟩⟩, ⟨.polynomial 34, [8], ⟨123, true, (77009/200000)⟩⟩, ⟨.polynomial 35, [2], ⟨134, false, (710731/1000000)⟩⟩]
def state22 : List Endpoint := [⟨134, false, (710731/1000000)⟩, ⟨123, true, (77009/200000)⟩, ⟨37, true, (278659/1000000)⟩, ⟨145, true, (289269/1000000)⟩, ⟨378, true, (16293/50000)⟩, ⟨135, true, (458787/1000000)⟩, ⟨134, true, (99683/200000)⟩, ⟨256, true, (399899/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 35, [6], ⟨145, false, (100317/200000)⟩⟩, ⟨.polynomial 78, [31], ⟨135, false, (411463/500000)⟩⟩, ⟨.polynomial 78, [7], ⟨345, false, (541213/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,1, true⟩, [57, 70, 75, 36, 4, 76], ⟨127, true, (170433/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,4, true⟩, [58, 71, 76, 37, 59, 1], ⟨347, false, (520379/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [58, 70, 75, 32, 85, 17, 31], ⟨46, true, (172487/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [59, 71, 76, 33, 80, 12, 29], ⟨146, true, (55339/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [60, 72, 77, 34, 32, 35, 38], ⟨467, true, (196969/1000000)⟩⟩]
def state23 : List Endpoint := [⟨467, true, (196969/1000000)⟩, ⟨146, true, (55339/200000)⟩, ⟨46, true, (172487/1000000)⟩, ⟨347, false, (520379/1000000)⟩, ⟨127, true, (170433/1000000)⟩, ⟨345, false, (541213/1000000)⟩, ⟨135, false, (411463/500000)⟩, ⟨145, false, (100317/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [61, 73, 78, 35, 32, 47, 45], ⟨469, true, (60757/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [62, 74, 79, 36, 5, 30, 24], ⟨167, true, (44563/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,9, false⟩, [63, 75, 80, 37, 24, 30, 67], ⟨679, true, (119303/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 2,3, true⟩, [45, 70, 20, 83, 65, 56], ⟨237, false, (561609/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 2,4, true⟩, [46, 71, 21, 84, 63, 30], ⟨247, false, (56889/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, false⟩, [13, 6, 32, 82, 67, 64, 86], ⟨256, false, (304357/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, true⟩, [14, 7, 33, 83, 12, 13], ⟨156, false, (324787/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [10, 7, 81, 84, 27, 17], ⟨36, true, (56747/500000)⟩⟩]
def state24 : List Endpoint := [⟨36, true, (56747/500000)⟩, ⟨156, false, (324787/500000)⟩, ⟨256, false, (304357/500000)⟩, ⟨247, false, (56889/125000)⟩, ⟨237, false, (561609/1000000)⟩, ⟨679, true, (119303/1000000)⟩, ⟨167, true, (44563/250000)⟩, ⟨469, true, (60757/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [11, 8, 82, 85, 26, 49], ⟨236, true, (26927/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [12, 9, 83, 86, 18, 91, 13], ⟨126, true, (297057/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [13, 10, 84, 87, 57, 38], ⟨369, true, (58133/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [14, 11, 85, 88, 16, 59], ⟨456, false, (386421/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, true⟩, [15, 12, 86, 89, 67, 63, 52], ⟨569, false, (113001/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [20, 82, 84, 43, 31, 50, 22], ⟨237, true, (104107/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [21, 83, 85, 44, 40, 29, 4], ⟨267, true, (5889/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,9, true⟩, [22, 84, 86, 45, 66, 65], ⟨579, false, (202833/1000000)⟩⟩]
def state25 : List Endpoint := [⟨579, false, (202833/1000000)⟩, ⟨267, true, (5889/25000)⟩, ⟨237, true, (104107/250000)⟩, ⟨569, false, (113001/200000)⟩, ⟨456, false, (386421/1000000)⟩, ⟨369, true, (58133/500000)⟩, ⟨126, true, (297057/1000000)⟩, ⟨236, true, (26927/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [3, 13, 82, 83, 88, 86, 61], ⟨478, true, (27653/250000)⟩⟩, ⟨.polynomial 90, [54, 69], ⟨35, true, (46723/100000)⟩⟩, ⟨.polynomial 43, [10, 20, 95], ⟨34, true, (378981/1000000)⟩⟩, ⟨.polynomial 44, [10, 45, 96], ⟨234, true, (392337/1000000)⟩⟩, ⟨.polynomial 0, [6, 100, 95], ⟨235, true, (150607/250000)⟩⟩, ⟨.polynomial 0, [83, 7, 101], ⟨357, false, (243561/1000000)⟩⟩, ⟨.polynomial 45, [102, 7, 89], ⟨256, true, (10539/25000)⟩⟩, ⟨.polynomial 46, [100, 50, 24], ⟨134, true, (257473/500000)⟩⟩]
def state26 : List Endpoint := [⟨134, true, (257473/500000)⟩, ⟨256, true, (10539/25000)⟩, ⟨357, false, (243561/1000000)⟩, ⟨235, true, (150607/250000)⟩, ⟨234, true, (392337/1000000)⟩, ⟨34, true, (378981/1000000)⟩, ⟨35, true, (46723/100000)⟩, ⟨478, true, (27653/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨134, true, (257473/500000)⟩, ⟨256, true, (10539/25000)⟩, ⟨357, false, (243561/1000000)⟩, ⟨235, true, (150607/250000)⟩, ⟨234, true, (392337/1000000)⟩, ⟨34, true, (378981/1000000)⟩, ⟨35, true, (46723/100000)⟩, ⟨478, true, (27653/250000)⟩, ⟨579, false, (202833/1000000)⟩, ⟨237, true, (104107/250000)⟩, ⟨456, false, (386421/1000000)⟩, ⟨369, true, (58133/500000)⟩, ⟨156, false, (324787/500000)⟩, ⟨256, false, (304357/500000)⟩, ⟨247, false, (56889/125000)⟩, ⟨237, false, (561609/1000000)⟩, ⟨679, true, (119303/1000000)⟩, ⟨167, true, (44563/250000)⟩, ⟨469, true, (60757/200000)⟩, ⟨467, true, (196969/1000000)⟩, ⟨146, true, (55339/200000)⟩, ⟨46, true, (172487/1000000)⟩, ⟨347, false, (520379/1000000)⟩, ⟨345, false, (541213/1000000)⟩, ⟨135, false, (411463/500000)⟩, ⟨134, false, (710731/1000000)⟩, ⟨123, true, (77009/200000)⟩, ⟨37, true, (278659/1000000)⟩, ⟨378, true, (16293/50000)⟩, ⟨245, true, (91231/200000)⟩, ⟨45, true, (297047/1000000)⟩, ⟨13, true, (94269/500000)⟩, ⟨178, true, (18207/125000)⟩, ⟨689, true, (41373/250000)⟩, ⟨246, true, (82351/500000)⟩, ⟨379, true, (31113/200000)⟩, ⟨179, true, (107421/1000000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨457, false, (216291/1000000)⟩, ⟨378, false, (243467/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 32, 33, 34, 36, 40, 43, 45, 47, 48, 50, 52, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 47, [68, 65, 19], ⟨347, true, (382969/1000000)⟩⟩, ⟨.polynomial 48, [69, 12, 19], ⟨349, true, (513051/1000000)⟩⟩, ⟨.polynomial 50, [66, 13, 35], ⟨389, true, (187379/500000)⟩⟩, ⟨.polynomial 91, [63, 61, 20], ⟨156, true, (91063/250000)⟩⟩, ⟨.polynomial 51, [62, 61, 20], ⟨569, true, (305303/1000000)⟩⟩, ⟨.polynomial 79, [31, 76, 14, 77, 58], ⟨127, true, (23311/125000)⟩⟩, ⟨.polynomial 80, [11, 71, 33, 74, 28], ⟨36, true, (11753/100000)⟩⟩, ⟨.polynomial 92, [11, 72, 16, 75, 29], ⟨236, true, (144539/1000000)⟩⟩]
def state27 : List Endpoint := [⟨236, true, (144539/1000000)⟩, ⟨36, true, (11753/100000)⟩, ⟨127, true, (23311/125000)⟩, ⟨569, true, (305303/1000000)⟩, ⟨156, true, (91063/250000)⟩, ⟨389, true, (187379/500000)⟩, ⟨349, true, (513051/1000000)⟩, ⟨347, true, (382969/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 93, [76, 43, 6, 73, 30], ⟨369, true, (29873/250000)⟩⟩, ⟨.polynomial 53, [14, 72, 39, 76, 32], ⟨48, true, (58083/500000)⟩⟩, ⟨.polynomial 4, [14, 72, 83, 9, 35], ⟨247, true, (28003/100000)⟩⟩, ⟨.polynomial 4, [25, 36, 15, 73, 10], ⟨124, false, (749343/1000000)⟩⟩, ⟨.polynomial 82, [16, 50, 85, 10, 37], ⟨249, true, (16671/40000)⟩⟩, ⟨.polynomial 83, [42, 74, 47, 76, 23], ⟨248, true, (149421/1000000)⟩⟩, ⟨.polynomial 84, [14, 51, 81, 52, 61], ⟨148, true, (4527/31250)⟩⟩, ⟨.polynomial 94, [87, 73, 86, 11, 28], ⟨157, true, (5877/62500)⟩⟩]
def state28 : List Endpoint := [⟨157, true, (5877/62500)⟩, ⟨148, true, (4527/31250)⟩, ⟨248, true, (149421/1000000)⟩, ⟨249, true, (16671/40000)⟩, ⟨124, false, (749343/1000000)⟩, ⟨247, true, (28003/100000)⟩, ⟨48, true, (58083/500000)⟩, ⟨369, true, (29873/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 6, [88, 11, 17, 75, 28], ⟨259, true, (178429/1000000)⟩⟩, ⟨.polynomial 85, [43, 55, 87, 17, 5], ⟨139, true, (166677/1000000)⟩⟩, ⟨.polynomial 55, [7, 84, 89, 17, 33], ⟨457, true, (109789/1000000)⟩⟩, ⟨.polynomial 10, [19, 90, 81, 22, 18, 91, 69], ⟨137, true, (58007/200000)⟩⟩, ⟨.polynomial 56, [48, 3, 76, 23, 17, 91, 69], ⟨379, true, (177547/1000000)⟩⟩, ⟨.polynomial 11, [94, 86, 83, 13, 15, 89, 35], ⟨136, true, (154371/1000000)⟩⟩, ⟨.polynomial 58, [83, 31, 91, 21, 8, 87, 62], ⟨246, true, (36243/200000)⟩⟩, ⟨.polynomial 86, [29, 85, 99, 22, 54, 4, 47], ⟨47, true, (24247/200000)⟩⟩]
def state29 : List Endpoint := [⟨47, true, (24247/200000)⟩, ⟨246, true, (36243/200000)⟩, ⟨136, true, (154371/1000000)⟩, ⟨379, true, (177547/1000000)⟩, ⟨137, true, (58007/200000)⟩, ⟨457, true, (109789/1000000)⟩, ⟨139, true, (166677/1000000)⟩, ⟨259, true, (178429/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 23, [24, 93, 97, 88, 50, 85, 78], ⟨168, true, (2916/15625)⟩⟩, ⟨.polynomial 60, [24, 94, 14, 89, 34, 86, 79], ⟨678, true, (152103/1000000)⟩⟩, ⟨.polynomial 87, [64, 90, 8, 87, 24, 1, 51], ⟨689, true, (182697/1000000)⟩⟩, ⟨.polynomial 95, [31, 59, 100, 55, 53, 34, 52], ⟨278, true, (334919/1000000)⟩⟩, ⟨.polynomial 88, [28, 84, 66, 56, 10, 35, 75], ⟨178, true, (15667/100000)⟩⟩, ⟨.polynomial 62, [32, 65, 101, 8, 55, 86, 53], ⟨279, true, (176353/1000000)⟩⟩, ⟨.polynomial 96, [73, 108, 33], ⟨35, true, (257049/500000)⟩⟩, ⟨.polynomial 64, [74, 108, 57], ⟨13, true, (45809/200000)⟩⟩]
def state30 : List Endpoint := [⟨13, true, (45809/200000)⟩, ⟨35, true, (257049/500000)⟩, ⟨279, true, (176353/1000000)⟩, ⟨178, true, (15667/100000)⟩, ⟨278, true, (334919/1000000)⟩, ⟨689, true, (182697/1000000)⟩, ⟨678, true, (152103/1000000)⟩, ⟨168, true, (2916/15625)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨13, true, (45809/200000)⟩, ⟨35, true, (257049/500000)⟩, ⟨279, true, (176353/1000000)⟩, ⟨178, true, (15667/100000)⟩, ⟨278, true, (334919/1000000)⟩, ⟨689, true, (182697/1000000)⟩, ⟨678, true, (152103/1000000)⟩, ⟨47, true, (24247/200000)⟩, ⟨246, true, (36243/200000)⟩, ⟨136, true, (154371/1000000)⟩, ⟨379, true, (177547/1000000)⟩, ⟨137, true, (58007/200000)⟩, ⟨457, true, (109789/1000000)⟩, ⟨157, true, (5877/62500)⟩, ⟨148, true, (4527/31250)⟩, ⟨249, true, (16671/40000)⟩, ⟨247, true, (28003/100000)⟩, ⟨48, true, (58083/500000)⟩, ⟨369, true, (29873/250000)⟩, ⟨236, true, (144539/1000000)⟩, ⟨36, true, (11753/100000)⟩, ⟨347, true, (382969/1000000)⟩, ⟨357, false, (243561/1000000)⟩, ⟨235, true, (150607/250000)⟩, ⟨478, true, (27653/250000)⟩, ⟨579, false, (202833/1000000)⟩, ⟨237, true, (104107/250000)⟩, ⟨256, false, (304357/500000)⟩, ⟨167, true, (44563/250000)⟩, ⟨469, true, (60757/200000)⟩, ⟨146, true, (55339/200000)⟩, ⟨46, true, (172487/1000000)⟩, ⟨179, true, (107421/1000000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨457, false, (216291/1000000)⟩, ⟨378, false, (243467/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 16, 17, 19, 21, 22, 23, 24, 25, 31, 34, 35, 39, 40, 41, 45, 49, 50, 52, 53, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 25, [20, 31, 63], ⟨34, true, (383017/1000000)⟩⟩, ⟨.polynomial 65, [8, 71, 13], ⟨45, true, (40503/125000)⟩⟩, ⟨.polynomial 66, [21, 10, 65], ⟨234, true, (209377/500000)⟩⟩, ⟨.polynomial 89, [43, 29, 63], ⟨267, true, (262021/1000000)⟩⟩, ⟨.polynomial 27, [20, 70, 16], ⟨245, true, (482819/1000000)⟩⟩, ⟨.polynomial 28, [71, 1, 59], ⟨256, true, (448021/1000000)⟩⟩, ⟨.polynomial 97, [27, 28, 18], ⟨345, true, (249197/1000000)⟩⟩, ⟨.polynomial 68, [70, 16, 37], ⟨134, true, (262033/500000)⟩⟩]
def state31 : List Endpoint := [⟨134, true, (262033/500000)⟩, ⟨345, true, (249197/1000000)⟩, ⟨256, true, (448021/1000000)⟩, ⟨245, true, (482819/1000000)⟩, ⟨267, true, (262021/1000000)⟩, ⟨234, true, (209377/500000)⟩, ⟨45, true, (40503/125000)⟩, ⟨34, true, (383017/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 31, [71, 26, 37], ⟨349, true, (516277/1000000)⟩⟩, ⟨.polynomial 69, [70, 20, 22], ⟨135, true, (477067/1000000)⟩⟩, ⟨.polynomial 98, [71, 20, 63], ⟨359, true, (363547/1000000)⟩⟩, ⟨.polynomial 70, [71, 70, 17], ⟨378, true, (338103/1000000)⟩⟩, ⟨.polynomial 72, [24, 69, 25], ⟨145, true, (296821/1000000)⟩⟩, ⟨.polynomial 99, [26, 67, 41], ⟨156, true, (91321/250000)⟩⟩, ⟨.polynomial 76, [40, 53], ⟨37, true, (78767/250000)⟩⟩, ⟨.polynomial 34, [12], ⟨123, true, (209377/500000)⟩⟩]
def state32 : List Endpoint := [⟨123, true, (209377/500000)⟩, ⟨37, true, (78767/250000)⟩, ⟨156, true, (91321/250000)⟩, ⟨145, true, (296821/1000000)⟩, ⟨378, true, (338103/1000000)⟩, ⟨359, true, (363547/1000000)⟩, ⟨135, true, (477067/1000000)⟩, ⟨349, true, (516277/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 35, [3], ⟨134, false, (703179/1000000)⟩⟩, ⟨.polynomial 35, [9], ⟨145, false, (237967/500000)⟩⟩, ⟨.polynomial 78, [11], ⟨135, false, (750803/1000000)⟩⟩, ⟨.polynomial 78, [9], ⟨345, false, (522933/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,1, true⟩, [69, 81, 86, 46, 4, 87], ⟨127, true, (190651/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,4, true⟩, [70, 82, 87, 47, 71, 1], ⟨347, false, (502679/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [70, 81, 86, 41, 95, 21, 39], ⟨46, true, (2859/15625)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [71, 82, 87, 42, 91, 15, 37], ⟨146, true, (286219/1000000)⟩⟩]
def state33 : List Endpoint := [⟨146, true, (286219/1000000)⟩, ⟨46, true, (2859/15625)⟩, ⟨347, false, (502679/1000000)⟩, ⟨127, true, (190651/1000000)⟩, ⟨345, false, (522933/1000000)⟩, ⟨135, false, (750803/1000000)⟩, ⟨145, false, (237967/500000)⟩, ⟨134, false, (703179/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [72, 83, 88, 43, 40, 45, 48], ⟨467, true, (205407/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [73, 84, 89, 44, 40, 16, 58], ⟨469, true, (314381/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [74, 85, 90, 45, 5, 37, 29], ⟨167, true, (96289/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,9, false⟩, [75, 86, 91, 46, 29, 37, 79], ⟨679, true, (129027/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 2,3, true⟩, [55, 82, 24, 94, 77, 68], ⟨237, false, (560703/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 2,4, true⟩, [56, 83, 25, 95, 75, 37], ⟨247, false, (112869/250000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,1, false⟩, [57, 84, 26, 96, 97, 16], ⟨157, true, (94189/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, false⟩, [14, 7, 40, 94, 80, 77, 98], ⟨256, false, (151587/250000)⟩⟩]
def state34 : List Endpoint := [⟨256, false, (151587/250000)⟩, ⟨157, true, (94189/1000000)⟩, ⟨247, false, (112869/250000)⟩, ⟨237, false, (560703/1000000)⟩, ⟨679, true, (129027/1000000)⟩, ⟨167, true, (96289/500000)⟩, ⟨469, true, (314381/1000000)⟩, ⟨467, true, (205407/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,1, true⟩, [15, 8, 41, 95, 13, 14], ⟨156, false, (295581/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [11, 8, 93, 96, 32, 18], ⟨36, true, (129151/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [12, 9, 94, 97, 31, 60], ⟨236, true, (30903/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [13, 10, 95, 98, 19, 103, 14], ⟨126, true, (81777/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [14, 11, 96, 99, 27, 46], ⟨369, true, (128363/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [15, 12, 97, 100, 17, 72], ⟨456, false, (73891/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, true⟩, [16, 13, 98, 101, 80, 76, 63], ⟨569, false, (557963/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [21, 8, 96, 51, 38, 40, 39], ⟨37, true, (315217/1000000)⟩⟩]
def state35 : List Endpoint := [⟨37, true, (315217/1000000)⟩, ⟨569, false, (557963/1000000)⟩, ⟨456, false, (73891/200000)⟩, ⟨369, true, (128363/1000000)⟩, ⟨126, true, (81777/250000)⟩, ⟨236, true, (30903/200000)⟩, ⟨36, true, (129151/1000000)⟩, ⟨156, false, (295581/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [22, 9, 97, 52, 37, 63, 24], ⟨237, true, (113661/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [23, 10, 98, 53, 49, 35, 5], ⟨267, true, (53401/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,9, true⟩, [24, 11, 99, 54, 80, 79], ⟨579, false, (40069/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [4, 15, 96, 97, 101, 99, 76], ⟨478, true, (55417/500000)⟩⟩, ⟨.polynomial 43, [10, 21, 107], ⟨34, true, (405127/1000000)⟩⟩, ⟨.polynomial 44, [10, 53, 108], ⟨234, true, (42873/100000)⟩⟩, ⟨.polynomial 0, [5, 112, 107], ⟨235, true, (160161/250000)⟩⟩, ⟨.polynomial 0, [96, 6, 113], ⟨357, false, (41069/200000)⟩⟩]
def state36 : List Endpoint := [⟨357, false, (41069/200000)⟩, ⟨235, true, (160161/250000)⟩, ⟨234, true, (42873/100000)⟩, ⟨34, true, (405127/1000000)⟩, ⟨478, true, (55417/500000)⟩, ⟨579, false, (40069/200000)⟩, ⟨267, true, (53401/200000)⟩, ⟨237, true, (113661/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨357, false, (41069/200000)⟩, ⟨235, true, (160161/250000)⟩, ⟨234, true, (42873/100000)⟩, ⟨34, true, (405127/1000000)⟩, ⟨478, true, (55417/500000)⟩, ⟨579, false, (40069/200000)⟩, ⟨267, true, (53401/200000)⟩, ⟨237, true, (113661/250000)⟩, ⟨37, true, (315217/1000000)⟩, ⟨456, false, (73891/200000)⟩, ⟨369, true, (128363/1000000)⟩, ⟨156, false, (295581/500000)⟩, ⟨256, false, (151587/250000)⟩, ⟨157, true, (94189/1000000)⟩, ⟨247, false, (112869/250000)⟩, ⟨237, false, (560703/1000000)⟩, ⟨679, true, (129027/1000000)⟩, ⟨167, true, (96289/500000)⟩, ⟨469, true, (314381/1000000)⟩, ⟨467, true, (205407/1000000)⟩, ⟨146, true, (286219/1000000)⟩, ⟨46, true, (2859/15625)⟩, ⟨347, false, (502679/1000000)⟩, ⟨345, false, (522933/1000000)⟩, ⟨135, false, (750803/1000000)⟩, ⟨134, false, (703179/1000000)⟩, ⟨123, true, (209377/500000)⟩, ⟨378, true, (338103/1000000)⟩, ⟨359, true, (363547/1000000)⟩, ⟨345, true, (249197/1000000)⟩, ⟨245, true, (482819/1000000)⟩, ⟨45, true, (40503/125000)⟩, ⟨13, true, (45809/200000)⟩, ⟨35, true, (257049/500000)⟩, ⟨178, true, (15667/100000)⟩, ⟨278, true, (334919/1000000)⟩, ⟨689, true, (182697/1000000)⟩, ⟨246, true, (36243/200000)⟩, ⟨136, true, (154371/1000000)⟩, ⟨379, true, (177547/1000000)⟩, ⟨137, true, (58007/200000)⟩, ⟨179, true, (107421/1000000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨457, false, (216291/1000000)⟩, ⟨378, false, (243467/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 31, 32, 36, 37, 41, 43, 46, 48, 49, 51, 52, 53, 56, 57, 58, 59, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 45, [75, 6, 63], ⟨256, true, (90601/200000)⟩⟩, ⟨.polynomial 46, [73, 39, 21], ⟨134, true, (53359/100000)⟩⟩, ⟨.polynomial 47, [74, 71, 21], ⟨347, true, (391407/1000000)⟩⟩, ⟨.polynomial 48, [75, 13, 21], ⟨349, true, (8371/15625)⟩⟩, ⟨.polynomial 100, [74, 44, 17], ⟨135, true, (59653/125000)⟩⟩, ⟨.polynomial 50, [73, 15, 41], ⟨389, true, (20203/50000)⟩⟩, ⟨.polynomial 91, [19, 69, 23], ⟨156, true, (379767/1000000)⟩⟩, ⟨.polynomial 51, [70, 69, 23], ⟨569, true, (315027/1000000)⟩⟩]
def state37 : List Endpoint := [⟨569, true, (315027/1000000)⟩, ⟨156, true, (379767/1000000)⟩, ⟨389, true, (20203/50000)⟩, ⟨135, true, (59653/125000)⟩, ⟨349, true, (8371/15625)⟩, ⟨347, true, (391407/1000000)⟩, ⟨134, true, (53359/100000)⟩, ⟨256, true, (90601/200000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 79, [34, 83, 15, 84, 66], ⟨127, true, (203401/1000000)⟩⟩, ⟨.polynomial 80, [12, 78, 17, 81, 31], ⟨36, true, (133269/1000000)⟩⟩, ⟨.polynomial 92, [12, 79, 17, 82, 32], ⟨236, true, (163431/1000000)⟩⟩, ⟨.polynomial 101, [67, 35, 37, 39, 12], ⟨139, false, (322417/500000)⟩⟩, ⟨.polynomial 93, [84, 51, 8, 81, 34], ⟨369, true, (26393/200000)⟩⟩, ⟨.polynomial 53, [16, 80, 44, 84, 36], ⟨48, true, (64837/500000)⟩⟩, ⟨.polynomial 4, [16, 80, 91, 11, 39], ⟨247, true, (18309/62500)⟩⟩, ⟨.polynomial 4, [29, 40, 17, 81, 12], ⟨124, false, (177307/250000)⟩⟩]
def state38 : List Endpoint := [⟨124, false, (177307/250000)⟩, ⟨247, true, (18309/62500)⟩, ⟨48, true, (64837/500000)⟩, ⟨369, true, (26393/200000)⟩, ⟨139, false, (322417/500000)⟩, ⟨236, true, (163431/1000000)⟩, ⟨36, true, (133269/1000000)⟩, ⟨127, true, (203401/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 83, [46, 81, 53, 83, 25], ⟨248, true, (10447/62500)⟩⟩, ⟨.polynomial 84, [15, 59, 88, 60, 69], ⟨148, true, (149307/1000000)⟩⟩, ⟨.polynomial 94, [94, 81, 93, 11, 30], ⟨157, true, (48389/500000)⟩⟩, ⟨.polynomial 6, [95, 11, 18, 83, 30], ⟨259, true, (102569/500000)⟩⟩, ⟨.polynomial 102, [52, 84, 98, 15, 8], ⟨15, true, (5093/50000)⟩⟩, ⟨.polynomial 85, [47, 64, 95, 19, 5], ⟨139, true, (23507/125000)⟩⟩, ⟨.polynomial 55, [7, 92, 97, 19, 37], ⟨457, true, (28377/250000)⟩⟩, ⟨.polynomial 103, [98, 50, 58, 93, 38], ⟨578, true, (111629/1000000)⟩⟩]
def state39 : List Endpoint := [⟨578, true, (111629/1000000)⟩, ⟨457, true, (28377/250000)⟩, ⟨139, true, (23507/125000)⟩, ⟨15, true, (5093/50000)⟩, ⟨259, true, (102569/500000)⟩, ⟨157, true, (48389/500000)⟩, ⟨148, true, (149307/1000000)⟩, ⟨248, true, (10447/62500)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 10, [22, 99, 90, 25, 21, 100, 79], ⟨137, true, (300771/1000000)⟩⟩, ⟨.polynomial 56, [52, 5, 86, 26, 19, 100, 79], ⟨379, true, (19839/100000)⟩⟩, ⟨.polynomial 11, [103, 95, 92, 15, 17, 98, 40], ⟨136, true, (16299/100000)⟩⟩, ⟨.polynomial 58, [92, 34, 100, 24, 10, 96, 72], ⟨246, true, (24189/125000)⟩⟩, ⟨.polynomial 104, [54, 47, 3, 0, 19, 100, 43], ⟨146, true, (58189/200000)⟩⟩, ⟨.polynomial 86, [62, 95, 8, 26, 61, 6, 53], ⟨47, true, (9463/62500)⟩⟩, ⟨.polynomial 105, [59, 103, 60, 98, 31, 95, 89], ⟨568, true, (193423/1000000)⟩⟩, ⟨.polynomial 60, [28, 104, 16, 99, 38, 96, 90], ⟨678, true, (160497/1000000)⟩⟩]
def state40 : List Endpoint := [⟨678, true, (160497/1000000)⟩, ⟨568, true, (193423/1000000)⟩, ⟨47, true, (9463/62500)⟩, ⟨146, true, (58189/200000)⟩, ⟨246, true, (24189/125000)⟩, ⟨136, true, (16299/100000)⟩, ⟨379, true, (19839/100000)⟩, ⟨137, true, (300771/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨678, true, (160497/1000000)⟩, ⟨568, true, (193423/1000000)⟩, ⟨47, true, (9463/62500)⟩, ⟨146, true, (58189/200000)⟩, ⟨246, true, (24189/125000)⟩, ⟨136, true, (16299/100000)⟩, ⟨379, true, (19839/100000)⟩, ⟨137, true, (300771/1000000)⟩, ⟨578, true, (111629/1000000)⟩, ⟨457, true, (28377/250000)⟩, ⟨139, true, (23507/125000)⟩, ⟨259, true, (102569/500000)⟩, ⟨157, true, (48389/500000)⟩, ⟨148, true, (149307/1000000)⟩, ⟨247, true, (18309/62500)⟩, ⟨48, true, (64837/500000)⟩, ⟨369, true, (26393/200000)⟩, ⟨236, true, (163431/1000000)⟩, ⟨36, true, (133269/1000000)⟩, ⟨127, true, (203401/1000000)⟩, ⟨349, true, (8371/15625)⟩, ⟨347, true, (391407/1000000)⟩, ⟨134, true, (53359/100000)⟩, ⟨357, false, (41069/200000)⟩, ⟨235, true, (160161/250000)⟩, ⟨234, true, (42873/100000)⟩, ⟨478, true, (55417/500000)⟩, ⟨579, false, (40069/200000)⟩, ⟨237, true, (113661/250000)⟩, ⟨256, false, (151587/250000)⟩, ⟨237, false, (560703/1000000)⟩, ⟨167, true, (96289/500000)⟩, ⟨469, true, (314381/1000000)⟩, ⟨46, true, (2859/15625)⟩, ⟨135, false, (750803/1000000)⟩, ⟨134, false, (703179/1000000)⟩, ⟨123, true, (209377/500000)⟩, ⟨378, true, (338103/1000000)⟩, ⟨178, true, (15667/100000)⟩, ⟨179, true, (107421/1000000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨457, false, (216291/1000000)⟩, ⟨378, false, (243467/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨124, true, (23343/55000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 17, 18, 19, 21, 22, 23, 28, 29, 30, 32, 33, 34, 36, 37, 39, 44, 47, 49, 50, 53, 56, 57, 58, 59, 66, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 106, [36, 0, 7, 71, 19, 66, 30], ⟨168, true, (6359/31250)⟩⟩, ⟨.polynomial 107, [65, 67, 8, 64, 22, 0, 36], ⟨678, true, (33069/200000)⟩⟩, ⟨.polynomial 87, [43, 68, 12, 65, 22, 1, 37], ⟨689, true, (103179/500000)⟩⟩, ⟨.polynomial 95, [28, 41, 77, 40, 39, 29, 38], ⟨278, true, (182797/500000)⟩⟩, ⟨.polynomial 88, [26, 63, 45, 41, 14, 30, 54], ⟨178, true, (164521/1000000)⟩⟩, ⟨.polynomial 62, [29, 44, 78, 11, 41, 65, 39], ⟨279, true, (209911/1000000)⟩⟩, ⟨.polynomial 96, [52, 84, 30], ⟨35, true, (276157/500000)⟩⟩, ⟨.polynomial 64, [53, 84, 43], ⟨13, true, (131377/500000)⟩⟩]
def state41 : List Endpoint := [⟨13, true, (131377/500000)⟩, ⟨35, true, (276157/500000)⟩, ⟨279, true, (209911/1000000)⟩, ⟨178, true, (164521/1000000)⟩, ⟨278, true, (182797/500000)⟩, ⟨689, true, (103179/500000)⟩, ⟨678, true, (33069/200000)⟩, ⟨168, true, (6359/31250)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 25, [26, 41, 78], ⟨34, true, (81849/200000)⟩⟩, ⟨.polynomial 65, [11, 85, 18], ⟨45, true, (89479/250000)⟩⟩, ⟨.polynomial 66, [27, 14, 80], ⟨234, true, (449943/1000000)⟩⟩, ⟨.polynomial 89, [58, 39, 78], ⟨267, true, (300237/1000000)⟩⟩, ⟨.polynomial 27, [26, 84, 21], ⟨245, true, (124863/250000)⟩⟩, ⟨.polynomial 108, [0, 24, 58], ⟨249, true, (45559/100000)⟩⟩, ⟨.polynomial 28, [86, 2, 75], ⟨256, true, (486237/1000000)⟩⟩, ⟨.polynomial 29, [87, 11, 23], ⟨258, true, (570223/1000000)⟩⟩]
def state42 : List Endpoint := [⟨258, true, (570223/1000000)⟩, ⟨256, true, (486237/1000000)⟩, ⟨249, true, (45559/100000)⟩, ⟨245, true, (124863/250000)⟩, ⟨267, true, (300237/1000000)⟩, ⟨234, true, (449943/1000000)⟩, ⟨45, true, (89479/250000)⟩, ⟨34, true, (81849/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 97, [37, 39, 25], ⟨345, true, (29957/100000)⟩⟩, ⟨.polynomial 68, [87, 22, 20], ⟨134, true, (109387/200000)⟩⟩, ⟨.polynomial 31, [88, 34, 50], ⟨349, true, (269673/500000)⟩⟩, ⟨.polynomial 69, [87, 26, 31], ⟨135, true, (490549/1000000)⟩⟩, ⟨.polynomial 98, [88, 26, 80], ⟨359, true, (38439/100000)⟩⟩, ⟨.polynomial 70, [88, 87, 19], ⟨378, true, (70269/200000)⟩⟩, ⟨.polynomial 72, [31, 86, 34], ⟨145, true, (151643/500000)⟩⟩, ⟨.polynomial 99, [35, 84, 54], ⟨156, true, (95589/250000)⟩⟩]
def state43 : List Endpoint := [⟨156, true, (95589/250000)⟩, ⟨145, true, (151643/500000)⟩, ⟨378, true, (70269/200000)⟩, ⟨359, true, (38439/100000)⟩, ⟨135, true, (490549/1000000)⟩, ⟨349, true, (269673/500000)⟩, ⟨134, true, (109387/200000)⟩, ⟨345, true, (29957/100000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 76, [52, 70], ⟨37, true, (171991/500000)⟩⟩, ⟨.polynomial 34, [14], ⟨123, true, (449943/1000000)⟩⟩, ⟨.polynomial 35, [3], ⟨134, false, (348357/500000)⟩⟩, ⟨.polynomial 35, [9], ⟨145, false, (90613/200000)⟩⟩, ⟨.polynomial 78, [11], ⟨135, false, (70043/100000)⟩⟩, ⟨.polynomial 78, [9], ⟨345, false, (509451/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,1, true⟩, [86, 98, 102, 58, 4, 103], ⟨127, true, (207253/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,4, true⟩, [87, 99, 103, 59, 88, 1], ⟨347, false, (487583/1000000)⟩⟩]
def state44 : List Endpoint := [⟨347, false, (487583/1000000)⟩, ⟨127, true, (207253/1000000)⟩, ⟨345, false, (509451/1000000)⟩, ⟨135, false, (70043/100000)⟩, ⟨145, false, (90613/200000)⟩, ⟨134, false, (348357/500000)⟩, ⟨123, true, (449943/1000000)⟩, ⟨37, true, (171991/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [87, 98, 103, 49, 111, 23, 47], ⟨46, true, (39263/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,5, false⟩, [88, 99, 104, 50, 20, 16, 98], ⟨456, true, (224541/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [89, 100, 105, 51, 108, 16, 47], ⟨146, true, (146831/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [90, 101, 106, 52, 49, 56, 61], ⟨467, true, (52529/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [91, 102, 107, 53, 22, 17, 76], ⟨469, true, (16383/50000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [92, 103, 108, 54, 6, 44, 32], ⟨167, true, (101463/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,9, false⟩, [93, 104, 109, 55, 32, 44, 97], ⟨679, true, (140701/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,4, true⟩, [68, 100, 27, 111, 118, 97, 6], ⟨47, false, (211793/500000)⟩⟩]
def state45 : List Endpoint := [⟨47, false, (211793/500000)⟩, ⟨679, true, (140701/1000000)⟩, ⟨167, true, (101463/500000)⟩, ⟨469, true, (16383/50000)⟩, ⟨467, true, (52529/250000)⟩, ⟨146, true, (146831/500000)⟩, ⟨456, true, (224541/1000000)⟩, ⟨46, true, (39263/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨47, false, (211793/500000)⟩, ⟨679, true, (140701/1000000)⟩, ⟨167, true, (101463/500000)⟩, ⟨469, true, (16383/50000)⟩, ⟨467, true, (52529/250000)⟩, ⟨146, true, (146831/500000)⟩, ⟨456, true, (224541/1000000)⟩, ⟨46, true, (39263/200000)⟩, ⟨347, false, (487583/1000000)⟩, ⟨345, false, (509451/1000000)⟩, ⟨135, false, (70043/100000)⟩, ⟨145, false, (90613/200000)⟩, ⟨134, false, (348357/500000)⟩, ⟨123, true, (449943/1000000)⟩, ⟨37, true, (171991/500000)⟩, ⟨156, true, (95589/250000)⟩, ⟨378, true, (70269/200000)⟩, ⟨359, true, (38439/100000)⟩, ⟨349, true, (269673/500000)⟩, ⟨345, true, (29957/100000)⟩, ⟨258, true, (570223/1000000)⟩, ⟨256, true, (486237/1000000)⟩, ⟨245, true, (124863/250000)⟩, ⟨267, true, (300237/1000000)⟩, ⟨234, true, (449943/1000000)⟩, ⟨45, true, (89479/250000)⟩, ⟨34, true, (81849/200000)⟩, ⟨13, true, (131377/500000)⟩, ⟨35, true, (276157/500000)⟩, ⟨178, true, (164521/1000000)⟩, ⟨278, true, (182797/500000)⟩, ⟨689, true, (103179/500000)⟩, ⟨568, true, (193423/1000000)⟩, ⟨246, true, (24189/125000)⟩, ⟨136, true, (16299/100000)⟩, ⟨379, true, (19839/100000)⟩, ⟨137, true, (300771/1000000)⟩, ⟨457, true, (28377/250000)⟩, ⟨235, true, (160161/250000)⟩, ⟨579, false, (40069/200000)⟩, ⟨237, true, (113661/250000)⟩, ⟨256, false, (151587/250000)⟩, ⟨179, true, (107421/1000000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨457, false, (216291/1000000)⟩, ⟨378, false, (243467/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 41, 44, 45, 46, 47, 49, 64, 67, 68, 69, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 117, 118, 119, 120] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,6,5), 7, 2,3, true⟩, [41, 64, 23, 75, 59, 50], ⟨237, false, (559953/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 2,4, true⟩, [42, 65, 24, 76, 57, 34], ⟨247, false, (22433/50000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 2,8, true⟩, [43, 66, 25, 77, 57, 76], ⟨278, false, (283799/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,1, false⟩, [44, 67, 26, 78, 79, 18], ⟨157, true, (3887/40000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,8, true⟩, [45, 68, 27, 79, 24, 36], ⟨578, true, (937/8000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, false⟩, [17, 10, 39, 78, 64, 61, 81], ⟨256, false, (37763/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, true⟩, [18, 11, 40, 79, 16, 17], ⟨156, false, (274533/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [15, 11, 77, 80, 33, 21], ⟨36, true, (35917/250000)⟩⟩]
def state46 : List Endpoint := [⟨36, true, (35917/250000)⟩, ⟨156, false, (274533/500000)⟩, ⟨256, false, (37763/62500)⟩, ⟨578, true, (937/8000)⟩, ⟨157, true, (3887/40000)⟩, ⟨278, false, (283799/500000)⟩, ⟨247, false, (22433/50000)⟩, ⟨237, false, (559953/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [16, 12, 78, 81, 32, 48], ⟨236, true, (172537/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [17, 13, 79, 82, 27, 44], ⟨369, true, (140713/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [18, 14, 80, 83, 19, 55], ⟨456, false, (89091/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, true⟩, [19, 15, 81, 84, 63, 59, 50], ⟨569, false, (11029/20000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [23, 8, 79, 49, 38, 40, 39], ⟨37, true, (353611/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [24, 9, 80, 50, 37, 51, 26], ⟨237, true, (489087/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,9, true⟩, [25, 10, 81, 51, 62, 61], ⟨579, false, (197889/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [3, 16, 78, 79, 83, 81, 58], ⟨478, true, (22209/200000)⟩⟩]
def state47 : List Endpoint := [⟨478, true, (22209/200000)⟩, ⟨579, false, (197889/1000000)⟩, ⟨237, true, (489087/1000000)⟩, ⟨37, true, (353611/1000000)⟩, ⟨569, false, (11029/20000)⟩, ⟨456, false, (89091/250000)⟩, ⟨369, true, (140713/1000000)⟩, ⟨236, true, (172537/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 43, [8, 23, 89], ⟨34, true, (432983/1000000)⟩⟩, ⟨.polynomial 44, [8, 50, 90], ⟨234, true, (459049/1000000)⟩⟩, ⟨.polynomial 0, [4, 93, 89], ⟨235, true, (675087/1000000)⟩⟩, ⟨.polynomial 0, [78, 5, 94], ⟨357, false, (85451/500000)⟩⟩, ⟨.polynomial 1, [11, 94, 89], ⟨238, true, (358537/1000000)⟩⟩, ⟨.polynomial 45, [15, 96, 85], ⟨267, false, (13069/31250)⟩⟩, ⟨.polynomial 109, [97, 52, 17], ⟨258, true, (575719/1000000)⟩⟩, ⟨.polynomial 47, [96, 93, 27], ⟨347, true, (99029/250000)⟩⟩]
def state48 : List Endpoint := [⟨347, true, (99029/250000)⟩, ⟨258, true, (575719/1000000)⟩, ⟨267, false, (13069/31250)⟩, ⟨238, true, (358537/1000000)⟩, ⟨357, false, (85451/500000)⟩, ⟨235, true, (675087/1000000)⟩, ⟨234, true, (459049/1000000)⟩, ⟨34, true, (432983/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 48, [97, 14, 27], ⟨349, true, (561373/1000000)⟩⟩, ⟨.polynomial 50, [94, 15, 56], ⟨389, true, (440071/1000000)⟩⟩, ⟨.polynomial 91, [22, 90, 28], ⟨156, true, (393101/1000000)⟩⟩, ⟨.polynomial 51, [91, 90, 28], ⟨569, true, (326701/1000000)⟩⟩, ⟨.polynomial 110, [10, 104, 41, 50, 87], ⟨124, true, (112899/250000)⟩⟩, ⟨.polynomial 79, [42, 104, 15, 105, 88], ⟨127, true, (43749/200000)⟩⟩, ⟨.polynomial 111, [43, 7, 9, 106, 89], ⟨128, true, (92727/200000)⟩⟩, ⟨.polynomial 80, [14, 101, 18, 104, 39], ⟨36, true, (9377/62500)⟩⟩]
def state49 : List Endpoint := [⟨36, true, (9377/62500)⟩, ⟨128, true, (92727/200000)⟩, ⟨127, true, (43749/200000)⟩, ⟨124, true, (112899/250000)⟩, ⟨569, true, (326701/1000000)⟩, ⟨156, true, (393101/1000000)⟩, ⟨389, true, (440071/1000000)⟩, ⟨349, true, (561373/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 112, [14, 68, 45, 8, 31], ⟨134, true, (112973/200000)⟩⟩, ⟨.polynomial 112, [32, 45, 46, 9, 15], ⟨137, false, (461601/1000000)⟩⟩, ⟨.polynomial 92, [16, 104, 20, 107, 42], ⟨236, true, (45211/250000)⟩⟩, ⟨.polynomial 113, [35, 47, 18, 102, 11], ⟨14, false, (5147/8000)⟩⟩, ⟨.polynomial 114, [61, 102, 43, 104, 25], ⟨48, true, (144637/1000000)⟩⟩, ⟨.polynomial 4, [19, 104, 8, 13, 49], ⟨247, true, (31803/100000)⟩⟩, ⟨.polynomial 4, [36, 50, 20, 105, 14], ⟨124, false, (681357/1000000)⟩⟩, ⟨.polynomial 83, [61, 105, 72, 107, 28], ⟨248, true, (90421/500000)⟩⟩]
def state50 : List Endpoint := [⟨248, true, (90421/500000)⟩, ⟨124, false, (681357/1000000)⟩, ⟨247, true, (31803/100000)⟩, ⟨48, true, (144637/1000000)⟩, ⟨14, false, (5147/8000)⟩, ⟨236, true, (45211/250000)⟩, ⟨137, false, (461601/1000000)⟩, ⟨134, true, (112973/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨248, true, (90421/500000)⟩, ⟨124, false, (681357/1000000)⟩, ⟨247, true, (31803/100000)⟩, ⟨48, true, (144637/1000000)⟩, ⟨14, false, (5147/8000)⟩, ⟨236, true, (45211/250000)⟩, ⟨137, false, (461601/1000000)⟩, ⟨134, true, (112973/200000)⟩, ⟨36, true, (9377/62500)⟩, ⟨128, true, (92727/200000)⟩, ⟨127, true, (43749/200000)⟩, ⟨124, true, (112899/250000)⟩, ⟨569, true, (326701/1000000)⟩, ⟨156, true, (393101/1000000)⟩, ⟨389, true, (440071/1000000)⟩, ⟨349, true, (561373/1000000)⟩, ⟨347, true, (99029/250000)⟩, ⟨267, false, (13069/31250)⟩, ⟨238, true, (358537/1000000)⟩, ⟨357, false, (85451/500000)⟩, ⟨235, true, (675087/1000000)⟩, ⟨234, true, (459049/1000000)⟩, ⟨478, true, (22209/200000)⟩, ⟨579, false, (197889/1000000)⟩, ⟨237, true, (489087/1000000)⟩, ⟨156, false, (274533/500000)⟩, ⟨256, false, (37763/62500)⟩, ⟨278, false, (283799/500000)⟩, ⟨247, false, (22433/50000)⟩, ⟨237, false, (559953/1000000)⟩, ⟨167, true, (101463/500000)⟩, ⟨469, true, (16383/50000)⟩, ⟨467, true, (52529/250000)⟩, ⟨456, true, (224541/1000000)⟩, ⟨135, false, (70043/100000)⟩, ⟨134, false, (348357/500000)⟩, ⟨123, true, (449943/1000000)⟩, ⟨378, true, (70269/200000)⟩, ⟨359, true, (38439/100000)⟩, ⟨345, true, (29957/100000)⟩, ⟨256, true, (486237/1000000)⟩, ⟨245, true, (124863/250000)⟩, ⟨35, true, (276157/500000)⟩, ⟨178, true, (164521/1000000)⟩, ⟨278, true, (182797/500000)⟩, ⟨246, true, (24189/125000)⟩, ⟨179, true, (107421/1000000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨378, false, (243467/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 26, 33, 34, 37, 38, 39, 42, 43, 44, 46, 50, 52, 53, 56, 57, 59, 61, 62, 68, 69, 70, 73, 82, 83, 84, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 94, [78, 66, 77, 13, 26], ⟨157, true, (99173/1000000)⟩⟩, ⟨.polynomial 6, [79, 13, 41, 68, 26], ⟨259, true, (57959/250000)⟩⟩, ⟨.polynomial 115, [82, 50, 81, 13, 6], ⟨129, true, (23547/250000)⟩⟩, ⟨.polynomial 85, [39, 51, 0, 10, 4], ⟨139, true, (210157/1000000)⟩⟩, ⟨.polynomial 55, [6, 77, 81, 20, 33], ⟨457, true, (118609/1000000)⟩⟩, ⟨.polynomial 103, [82, 42, 49, 78, 34], ⟨578, true, (119073/1000000)⟩⟩, ⟨.polynomial 10, [13, 83, 75, 26, 22, 84, 64], ⟨137, true, (311343/1000000)⟩⟩, ⟨.polynomial 56, [44, 5, 71, 27, 21, 84, 64], ⟨379, true, (220609/1000000)⟩⟩]
def state51 : List Endpoint := [⟨379, true, (220609/1000000)⟩, ⟨137, true, (311343/1000000)⟩, ⟨578, true, (119073/1000000)⟩, ⟨457, true, (118609/1000000)⟩, ⟨139, true, (210157/1000000)⟩, ⟨129, true, (23547/250000)⟩, ⟨259, true, (57959/250000)⟩, ⟨157, true, (99173/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 116, [43, 25, 77, 13, 1, 53, 24], ⟨126, false, (270507/500000)⟩⟩, ⟨.polynomial 117, [76, 33, 5, 86, 47, 19, 43], ⟨279, true, (212887/1000000)⟩⟩, ⟨.polynomial 118, [58, 28, 6, 10, 25, 19, 45], ⟨289, true, (265521/500000)⟩⟩, ⟨.polynomial 11, [22, 83, 80, 16, 21, 86, 39], ⟨136, true, (44109/250000)⟩⟩, ⟨.polynomial 119, [76, 17, 1, 84, 2, 83, 39], ⟨369, true, (75761/500000)⟩⟩, ⟨.polynomial 58, [81, 37, 89, 29, 13, 85, 62], ⟨246, true, (50901/250000)⟩⟩, ⟨.polynomial 120, [92, 6, 81, 38, 11, 87, 20], ⟨259, true, (29697/125000)⟩⟩, ⟨.polynomial 121, [98, 48, 57, 1, 96, 90, 76], ⟨46, true, (196919/1000000)⟩⟩]
def state52 : List Endpoint := [⟨46, true, (196919/1000000)⟩, ⟨259, true, (29697/125000)⟩, ⟨246, true, (50901/250000)⟩, ⟨369, true, (75761/500000)⟩, ⟨136, true, (44109/250000)⟩, ⟨289, true, (265521/500000)⟩, ⟨279, true, (212887/1000000)⟩, ⟨126, false, (270507/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 104, [52, 48, 9, 2, 26, 91, 45], ⟨146, true, (318373/1000000)⟩⟩, ⟨.polynomial 105, [56, 93, 58, 88, 37, 85, 79], ⟨568, true, (103859/500000)⟩⟩, ⟨.polynomial 60, [34, 94, 20, 89, 42, 86, 80], ⟨678, true, (169549/1000000)⟩⟩, ⟨.polynomial 106, [55, 0, 12, 95, 29, 90, 48], ⟨168, true, (112139/500000)⟩⟩, ⟨.polynomial 107, [89, 91, 13, 88, 36, 0, 55], ⟨678, true, (90743/500000)⟩⟩, ⟨.polynomial 95, [42, 64, 32, 58, 57, 43, 56], ⟨278, true, (407847/1000000)⟩⟩, ⟨.polynomial 88, [29, 86, 70, 59, 18, 44, 77], ⟨178, true, (174113/1000000)⟩⟩, ⟨.polynomial 62, [43, 69, 101, 15, 59, 88, 57], ⟨279, true, (303/1250)⟩⟩]
def state53 : List Endpoint := [⟨279, true, (303/1250)⟩, ⟨178, true, (174113/1000000)⟩, ⟨278, true, (407847/1000000)⟩, ⟨678, true, (90743/500000)⟩, ⟨168, true, (112139/500000)⟩, ⟨678, true, (169549/1000000)⟩, ⟨568, true, (103859/500000)⟩, ⟨146, true, (318373/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨279, true, (303/1250)⟩, ⟨178, true, (174113/1000000)⟩, ⟨278, true, (407847/1000000)⟩, ⟨678, true, (90743/500000)⟩, ⟨568, true, (103859/500000)⟩, ⟨146, true, (318373/1000000)⟩, ⟨46, true, (196919/1000000)⟩, ⟨259, true, (29697/125000)⟩, ⟨246, true, (50901/250000)⟩, ⟨369, true, (75761/500000)⟩, ⟨136, true, (44109/250000)⟩, ⟨126, false, (270507/500000)⟩, ⟨379, true, (220609/1000000)⟩, ⟨137, true, (311343/1000000)⟩, ⟨578, true, (119073/1000000)⟩, ⟨457, true, (118609/1000000)⟩, ⟨139, true, (210157/1000000)⟩, ⟨129, true, (23547/250000)⟩, ⟨157, true, (99173/1000000)⟩, ⟨247, true, (31803/100000)⟩, ⟨48, true, (144637/1000000)⟩, ⟨236, true, (45211/250000)⟩, ⟨36, true, (9377/62500)⟩, ⟨347, true, (99029/250000)⟩, ⟨267, false, (13069/31250)⟩, ⟨357, false, (85451/500000)⟩, ⟨235, true, (675087/1000000)⟩, ⟨478, true, (22209/200000)⟩, ⟨579, false, (197889/1000000)⟩, ⟨237, true, (489087/1000000)⟩, ⟨256, false, (37763/62500)⟩, ⟨167, true, (101463/500000)⟩, ⟨469, true, (16383/50000)⟩, ⟨135, false, (70043/100000)⟩, ⟨123, true, (449943/1000000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 23, 26, 27, 29, 32, 40, 41, 43, 44, 46, 47, 48, 50, 54, 55, 58, 60, 71, 72, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 25, [22, 6, 60], ⟨34, true, (439951/1000000)⟩⟩, ⟨.polynomial 66, [22, 9, 61], ⟨234, true, (59681/125000)⟩⟩, ⟨.polynomial 122, [42, 13, 12], ⟨123, false, (122397/200000)⟩⟩, ⟨.polynomial 122, [37, 43, 13], ⟨126, true, (94743/250000)⟩⟩, ⟨.polynomial 89, [44, 33, 61], ⟨267, true, (8367/25000)⟩⟩, ⟨.polynomial 27, [24, 67, 20], ⟨245, true, (529639/1000000)⟩⟩, ⟨.polynomial 108, [0, 13, 44], ⟨249, true, (103643/200000)⟩⟩, ⟨.polynomial 28, [69, 2, 58], ⟨256, true, (13017/25000)⟩⟩]
def state54 : List Endpoint := [⟨256, true, (13017/25000)⟩, ⟨249, true, (103643/200000)⟩, ⟨245, true, (529639/1000000)⟩, ⟨267, true, (8367/25000)⟩, ⟨126, true, (94743/250000)⟩, ⟨123, false, (122397/200000)⟩, ⟨234, true, (59681/125000)⟩, ⟨34, true, (439951/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 29, [70, 10, 22], ⟨258, true, (7749/12500)⟩⟩, ⟨.polynomial 97, [32, 34, 24], ⟨345, true, (343823/1000000)⟩⟩, ⟨.polynomial 68, [70, 20, 15], ⟨134, true, (587809/1000000)⟩⟩, ⟨.polynomial 31, [71, 20, 43], ⟨349, true, (286091/500000)⟩⟩, ⟨.polynomial 69, [70, 25, 30], ⟨135, true, (125879/250000)⟩⟩, ⟨.polynomial 123, [46, 29, 50], ⟨359, false, (739273/1000000)⟩⟩, ⟨.polynomial 70, [71, 70, 17], ⟨378, true, (183743/500000)⟩⟩, ⟨.polynomial 72, [30, 69, 33], ⟨145, true, (155391/500000)⟩⟩]
def state55 : List Endpoint := [⟨145, true, (155391/500000)⟩, ⟨378, true, (183743/500000)⟩, ⟨359, false, (739273/1000000)⟩, ⟨135, true, (125879/250000)⟩, ⟨349, true, (286091/500000)⟩, ⟨134, true, (587809/1000000)⟩, ⟨345, true, (343823/1000000)⟩, ⟨258, true, (7749/12500)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 99, [34, 67, 47], ⟨156, true, (395099/1000000)⟩⟩, ⟨.polynomial 76, [46, 56], ⟨37, true, (185021/500000)⟩⟩, ⟨.polynomial 124, [14, 42], ⟨127, true, (112023/500000)⟩⟩, ⟨.polynomial 34, [17], ⟨123, true, (59681/125000)⟩⟩, ⟨.polynomial 34, [17], ⟨234, false, (122397/200000)⟩⟩, ⟨.polynomial 35, [5], ⟨134, false, (344609/500000)⟩⟩, ⟨.polynomial 35, [11], ⟨145, false, (412191/1000000)⟩⟩, ⟨.polynomial 78, [13], ⟨135, false, (656177/1000000)⟩⟩]
def state56 : List Endpoint := [⟨135, false, (656177/1000000)⟩, ⟨145, false, (412191/1000000)⟩, ⟨134, false, (344609/500000)⟩, ⟨234, false, (122397/200000)⟩, ⟨123, true, (59681/125000)⟩, ⟨127, true, (112023/500000)⟩, ⟨37, true, (185021/500000)⟩, ⟨156, true, (395099/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 78, [11], ⟨345, false, (124121/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,4, true⟩, [72, 83, 87, 54, 4, 0], ⟨347, false, (461379/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [72, 82, 87, 47, 92, 25, 46], ⟨46, true, (42289/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [73, 83, 88, 48, 46, 50, 54], ⟨467, true, (21663/100000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [74, 84, 89, 49, 21, 16, 63], ⟨469, true, (21759/62500)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [75, 85, 90, 50, 10, 42, 30], ⟨167, true, (107137/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,9, false⟩, [76, 86, 91, 51, 30, 42, 79], ⟨679, true, (3811/25000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [75, 46, 93, 50, 48, 67, 83], ⟨179, true, (861/8000)⟩⟩]
def state57 : List Endpoint := [⟨179, true, (861/8000)⟩, ⟨679, true, (3811/25000)⟩, ⟨167, true, (107137/500000)⟩, ⟨469, true, (21759/62500)⟩, ⟨467, true, (21663/100000)⟩, ⟨46, true, (42289/200000)⟩, ⟨347, false, (461379/1000000)⟩, ⟨345, false, (124121/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,6,5), 7, 0,4, true⟩, [62, 83, 27, 94, 98, 80, 5], ⟨47, false, (210157/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 2,3, true⟩, [63, 84, 28, 95, 80, 73], ⟨237, false, (559269/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 2,4, true⟩, [64, 85, 29, 96, 78, 42], ⟨247, false, (446251/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 2,8, true⟩, [65, 86, 30, 97, 78, 96], ⟨278, false, (113327/200000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,1, false⟩, [66, 87, 31, 98, 99, 19], ⟨157, true, (99481/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,8, true⟩, [67, 88, 32, 99, 28, 41], ⟨578, true, (12739/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, false⟩, [16, 43, 48, 98, 85, 82, 101], ⟨256, false, (601361/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, true⟩, [17, 44, 49, 99, 15, 16], ⟨156, false, (505177/1000000)⟩⟩]
def state58 : List Endpoint := [⟨156, false, (505177/1000000)⟩, ⟨256, false, (601361/1000000)⟩, ⟨578, true, (12739/100000)⟩, ⟨157, true, (99481/1000000)⟩, ⟨278, false, (113327/200000)⟩, ⟨247, false, (446251/1000000)⟩, ⟨237, false, (559269/1000000)⟩, ⟨47, false, (210157/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨156, false, (505177/1000000)⟩, ⟨256, false, (601361/1000000)⟩, ⟨578, true, (12739/100000)⟩, ⟨157, true, (99481/1000000)⟩, ⟨278, false, (113327/200000)⟩, ⟨247, false, (446251/1000000)⟩, ⟨237, false, (559269/1000000)⟩, ⟨47, false, (210157/500000)⟩, ⟨179, true, (861/8000)⟩, ⟨679, true, (3811/25000)⟩, ⟨167, true, (107137/500000)⟩, ⟨469, true, (21759/62500)⟩, ⟨467, true, (21663/100000)⟩, ⟨46, true, (42289/200000)⟩, ⟨347, false, (461379/1000000)⟩, ⟨145, false, (412191/1000000)⟩, ⟨134, false, (344609/500000)⟩, ⟨234, false, (122397/200000)⟩, ⟨123, true, (59681/125000)⟩, ⟨37, true, (185021/500000)⟩, ⟨378, true, (183743/500000)⟩, ⟨359, false, (739273/1000000)⟩, ⟨349, true, (286091/500000)⟩, ⟨256, true, (13017/25000)⟩, ⟨245, true, (529639/1000000)⟩, ⟨234, true, (59681/125000)⟩, ⟨34, true, (439951/1000000)⟩, ⟨178, true, (174113/1000000)⟩, ⟨278, true, (407847/1000000)⟩, ⟨678, true, (90743/500000)⟩, ⟨246, true, (50901/250000)⟩, ⟨379, true, (220609/1000000)⟩, ⟨137, true, (311343/1000000)⟩, ⟨457, true, (118609/1000000)⟩, ⟨139, true, (210157/1000000)⟩, ⟨235, true, (675087/1000000)⟩, ⟨579, false, (197889/1000000)⟩, ⟨237, true, (489087/1000000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨459, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 22, 25, 26, 28, 32, 34, 38, 39, 41, 42, 43, 48, 52, 53, 55, 56, 66, 68, 69, 75, 76, 78, 80, 81, 82, 83, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [14, 12, 56, 59, 26, 19], ⟨36, true, (163269/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [15, 13, 57, 60, 26, 38], ⟨236, true, (24353/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [16, 14, 58, 61, 24, 33], ⟨369, true, (79901/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [17, 15, 59, 62, 19, 56], ⟨146, false, (196311/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,7, true⟩, [18, 16, 60, 63, 18], ⟨467, false, (275379/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, true⟩, [19, 17, 61, 64, 26, 45, 41], ⟨569, false, (531323/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 8,9, true⟩, [20, 18, 62, 65, 48, 44, 54], ⟨689, false, (176387/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [22, 10, 60, 40, 32, 42, 25], ⟨237, true, (13051/25000)⟩⟩]
def state59 : List Endpoint := [⟨237, true, (13051/25000)⟩, ⟨689, false, (176387/500000)⟩, ⟨569, false, (531323/1000000)⟩, ⟨467, false, (275379/1000000)⟩, ⟨146, false, (196311/500000)⟩, ⟨369, true, (79901/500000)⟩, ⟨236, true, (24353/125000)⟩, ⟨36, true, (163269/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [2, 17, 57, 58, 62, 60, 46], ⟨478, true, (6983/62500)⟩⟩, ⟨.polynomial 43, [8, 22, 68], ⟨34, true, (233857/500000)⟩⟩, ⟨.polynomial 44, [8, 40, 69], ⟨234, true, (122857/250000)⟩⟩, ⟨.polynomial 0, [3, 72, 68], ⟨235, true, (17701/25000)⟩⟩, ⟨.polynomial 0, [59, 4, 73], ⟨357, false, (137949/1000000)⟩⟩, ⟨.polynomial 1, [11, 73, 68], ⟨238, true, (47603/125000)⟩⟩, ⟨.polynomial 45, [15, 75, 64], ⟨267, false, (415361/1000000)⟩⟩, ⟨.polynomial 109, [76, 43, 17], ⟨258, true, (628237/1000000)⟩⟩]
def state60 : List Endpoint := [⟨258, true, (628237/1000000)⟩, ⟨267, false, (415361/1000000)⟩, ⟨238, true, (47603/125000)⟩, ⟨357, false, (137949/1000000)⟩, ⟨235, true, (17701/25000)⟩, ⟨234, true, (122857/250000)⟩, ⟨34, true, (233857/500000)⟩, ⟨478, true, (6983/62500)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 47, [75, 72, 28], ⟨347, true, (40263/100000)⟩⟩, ⟨.polynomial 48, [76, 14, 28], ⟨349, true, (300473/500000)⟩⟩, ⟨.polynomial 100, [75, 50, 21], ⟨135, true, (31489/62500)⟩⟩, ⟨.polynomial 91, [22, 69, 29], ⟨156, true, (81351/200000)⟩⟩, ⟨.polynomial 51, [70, 69, 29], ⟨569, true, (8461/25000)⟩⟩, ⟨.polynomial 110, [10, 83, 39, 45, 68], ⟨124, true, (499783/1000000)⟩⟩, ⟨.polynomial 125, [40, 45, 20, 84, 69], ⟨126, true, (395147/1000000)⟩⟩, ⟨.polynomial 79, [41, 84, 15, 85, 70], ⟨127, true, (14571/62500)⟩⟩]
def state61 : List Endpoint := [⟨127, true, (14571/62500)⟩, ⟨126, true, (395147/1000000)⟩, ⟨124, true, (499783/1000000)⟩, ⟨569, true, (8461/25000)⟩, ⟨156, true, (81351/200000)⟩, ⟨135, true, (31489/62500)⟩, ⟨349, true, (300473/500000)⟩, ⟨347, true, (40263/100000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 111, [42, 8, 10, 86, 71], ⟨128, true, (2627/5000)⟩⟩, ⟨.polynomial 126, [13, 8, 42, 12, 31], ⟨345, true, (358781/1000000)⟩⟩, ⟨.polynomial 112, [15, 58, 44, 9, 32], ⟨134, true, (617301/1000000)⟩⟩, ⟨.polynomial 112, [33, 43, 45, 10, 16], ⟨137, false, (98297/250000)⟩⟩, ⟨.polynomial 127, [17, 62, 46, 10, 44], ⟨239, true, (113229/200000)⟩⟩, ⟨.polynomial 92, [18, 85, 21, 88, 43], ⟨236, true, (51071/250000)⟩⟩, ⟨.polynomial 128, [18, 50, 76, 17, 36], ⟨358, true, (358337/1000000)⟩⟩, ⟨.polynomial 129, [49, 87, 1, 63, 37], ⟨136, true, (96559/500000)⟩⟩]
def state62 : List Endpoint := [⟨136, true, (96559/500000)⟩, ⟨358, true, (358337/1000000)⟩, ⟨236, true, (51071/250000)⟩, ⟨239, true, (113229/200000)⟩, ⟨137, false, (98297/250000)⟩, ⟨134, true, (617301/1000000)⟩, ⟨345, true, (358781/1000000)⟩, ⟨128, true, (2627/5000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 130, [50, 52, 18, 64, 38], ⟨138, true, (262863/500000)⟩⟩, ⟨.polynomial 131, [78, 5, 51, 64, 25], ⟨139, false, (45671/125000)⟩⟩, ⟨.polynomial 132, [93, 1, 92, 2, 50], ⟨368, true, (96997/1000000)⟩⟩, ⟨.polynomial 113, [42, 51, 25, 88, 18], ⟨14, false, (611457/1000000)⟩⟩, ⟨.polynomial 4, [25, 89, 14, 19, 52], ⟨247, true, (89569/250000)⟩⟩, ⟨.polynomial 4, [42, 53, 26, 90, 20], ⟨124, false, (325189/500000)⟩⟩, ⟨.polynomial 133, [68, 29, 1, 90, 33], ⟨248, true, (101801/500000)⟩⟩, ⟨.polynomial 94, [101, 89, 100, 19, 40], ⟨157, true, (20351/200000)⟩⟩]
def state63 : List Endpoint := [⟨157, true, (20351/200000)⟩, ⟨248, true, (101801/500000)⟩, ⟨124, false, (325189/500000)⟩, ⟨247, true, (89569/250000)⟩, ⟨14, false, (611457/1000000)⟩, ⟨368, true, (96997/1000000)⟩, ⟨139, false, (45671/125000)⟩, ⟨138, true, (262863/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨157, true, (20351/200000)⟩, ⟨248, true, (101801/500000)⟩, ⟨124, false, (325189/500000)⟩, ⟨14, false, (611457/1000000)⟩, ⟨368, true, (96997/1000000)⟩, ⟨139, false, (45671/125000)⟩, ⟨138, true, (262863/500000)⟩, ⟨358, true, (358337/1000000)⟩, ⟨236, true, (51071/250000)⟩, ⟨239, true, (113229/200000)⟩, ⟨137, false, (98297/250000)⟩, ⟨134, true, (617301/1000000)⟩, ⟨345, true, (358781/1000000)⟩, ⟨128, true, (2627/5000)⟩, ⟨127, true, (14571/62500)⟩, ⟨126, true, (395147/1000000)⟩, ⟨124, true, (499783/1000000)⟩, ⟨569, true, (8461/25000)⟩, ⟨156, true, (81351/200000)⟩, ⟨135, true, (31489/62500)⟩, ⟨347, true, (40263/100000)⟩, ⟨267, false, (415361/1000000)⟩, ⟨238, true, (47603/125000)⟩, ⟨235, true, (17701/25000)⟩, ⟨478, true, (6983/62500)⟩, ⟨237, true, (13051/25000)⟩, ⟨689, false, (176387/500000)⟩, ⟨146, false, (196311/500000)⟩, ⟨156, false, (505177/1000000)⟩, ⟨278, false, (113327/200000)⟩, ⟨237, false, (559269/1000000)⟩, ⟨179, true, (861/8000)⟩, ⟨679, true, (3811/25000)⟩, ⟨167, true, (107137/500000)⟩, ⟨469, true, (21759/62500)⟩, ⟨467, true, (21663/100000)⟩, ⟨134, false, (344609/500000)⟩, ⟨234, false, (122397/200000)⟩, ⟨123, true, (59681/125000)⟩, ⟨378, true, (183743/500000)⟩, ⟨256, true, (13017/25000)⟩, ⟨178, true, (174113/1000000)⟩, ⟨678, true, (90743/500000)⟩, ⟨246, true, (50901/250000)⟩, ⟨379, true, (220609/1000000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨236, false, (247407/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 28, 31, 32, 33, 36, 40, 44, 46, 48, 49, 50, 51, 52, 56, 57, 58, 60, 63, 67, 69, 70, 71, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 6, [66, 17, 40, 56, 28], ⟨259, true, (66039/250000)⟩⟩, ⟨.polynomial 115, [69, 47, 68, 17, 4], ⟨129, true, (53217/500000)⟩⟩, ⟨.polynomial 134, [4, 12, 40, 60, 13], ⟨127, false, (171163/500000)⟩⟩, ⟨.polynomial 85, [41, 49, 1, 14, 5], ⟨139, true, (123921/500000)⟩⟩, ⟨.polynomial 135, [42, 60, 2, 23, 9], ⟨125, true, (53659/200000)⟩⟩, ⟨.polynomial 136, [20, 36, 3, 38, 2], ⟨169, true, (47713/250000)⟩⟩, ⟨.polynomial 137, [12, 37, 2, 47, 16], ⟨189, true, (126827/500000)⟩⟩, ⟨.polynomial 138, [15, 40, 22, 67, 28], ⟨136, true, (96929/500000)⟩⟩]
def state64 : List Endpoint := [⟨136, true, (96929/500000)⟩, ⟨189, true, (126827/500000)⟩, ⟨169, true, (47713/250000)⟩, ⟨125, true, (53659/200000)⟩, ⟨139, true, (123921/500000)⟩, ⟨127, false, (171163/500000)⟩, ⟨129, true, (53217/500000)⟩, ⟨259, true, (66039/250000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 139, [23, 12, 72, 0, 55], ⟨168, true, (22779/100000)⟩⟩, ⟨.polynomial 140, [52, 3, 24, 43, 36], ⟨269, true, (224677/500000)⟩⟩, ⟨.polynomial 141, [74, 44, 0, 67, 36], ⟨246, true, (657/3125)⟩⟩, ⟨.polynomial 142, [74, 2, 3, 68, 38], ⟨368, true, (799/8000)⟩⟩, ⟨.polynomial 143, [37, 70, 26, 32, 22], ⟨247, true, (362211/1000000)⟩⟩, ⟨.polynomial 144, [38, 46, 27, 73, 34], ⟨137, true, (160753/500000)⟩⟩, ⟨.polynomial 145, [39, 55, 28, 53, 24], ⟨278, true, (112267/250000)⟩⟩, ⟨.polynomial 145, [44, 25, 29, 54, 40], ⟨178, false, (131331/500000)⟩⟩]
def state65 : List Endpoint := [⟨178, false, (131331/500000)⟩, ⟨278, true, (112267/250000)⟩, ⟨137, true, (160753/500000)⟩, ⟨247, true, (362211/1000000)⟩, ⟨368, true, (799/8000)⟩, ⟨246, true, (657/3125)⟩, ⟨269, true, (224677/500000)⟩, ⟨168, true, (22779/100000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 146, [41, 47, 30, 60, 26], ⟨279, true, (136851/500000)⟩⟩, ⟨.polynomial 147, [4, 72, 82, 52, 38], ⟨457, true, (129603/1000000)⟩⟩, ⟨.polynomial 148, [83, 60, 3, 73, 39], ⟨578, true, (70591/500000)⟩⟩, ⟨.polynomial 149, [84, 51, 2, 74, 40], ⟨579, true, (95413/1000000)⟩⟩, ⟨.polynomial 150, [6, 74, 59, 51, 4], ⟨379, true, (264411/1000000)⟩⟩, ⟨.polynomial 151, [34, 9, 85, 27, 73], ⟨168, true, (58471/250000)⟩⟩, ⟨.polynomial 152, [86, 61, 7, 10, 74], ⟨678, true, (182339/1000000)⟩⟩, ⟨.polynomial 153, [29, 77, 62, 16, 71], ⟨178, true, (205951/1000000)⟩⟩]
def state66 : List Endpoint := [⟨178, true, (205951/1000000)⟩, ⟨678, true, (182339/1000000)⟩, ⟨168, true, (58471/250000)⟩, ⟨379, true, (264411/1000000)⟩, ⟨579, true, (95413/1000000)⟩, ⟨578, true, (70591/500000)⟩, ⟨457, true, (129603/1000000)⟩, ⟨279, true, (136851/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 154, [81, 17, 69, 2, 50], ⟨148, true, (99733/500000)⟩⟩, ⟨.polynomial 155, [6, 34, 79, 48, 5, 47, 55], ⟨589, true, (162813/500000)⟩⟩, ⟨.polynomial 10, [37, 91, 84, 49, 46, 21, 36], ⟨245, true, (294109/500000)⟩⟩, ⟨.polynomial 156, [3, 50, 66, 22, 33, 92, 77], ⟨137, true, (69891/200000)⟩⟩, ⟨.polynomial 156, [4, 51, 67, 23, 34, 93, 38], ⟨258, true, (29839/40000)⟩⟩, ⟨.polynomial 156, [39, 79, 68, 24, 35, 94, 52], ⟨178, false, (257793/1000000)⟩⟩, ⟨.polynomial 116, [88, 38, 2, 19, 50, 45, 66], ⟨267, true, (365001/1000000)⟩⟩, ⟨.polynomial 157, [3, 95, 7, 39, 70, 46, 52], ⟨138, true, (33071/62500)⟩⟩]
def state67 : List Endpoint := [⟨138, true, (33071/62500)⟩, ⟨267, true, (365001/1000000)⟩, ⟨178, false, (257793/1000000)⟩, ⟨258, true, (29839/40000)⟩, ⟨137, true, (69891/200000)⟩, ⟨245, true, (294109/500000)⟩, ⟨589, true, (162813/500000)⟩, ⟨148, true, (99733/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨138, true, (33071/62500)⟩, ⟨267, true, (365001/1000000)⟩, ⟨178, false, (257793/1000000)⟩, ⟨258, true, (29839/40000)⟩, ⟨137, true, (69891/200000)⟩, ⟨245, true, (294109/500000)⟩, ⟨589, true, (162813/500000)⟩, ⟨148, true, (99733/500000)⟩, ⟨178, true, (205951/1000000)⟩, ⟨678, true, (182339/1000000)⟩, ⟨168, true, (58471/250000)⟩, ⟨379, true, (264411/1000000)⟩, ⟨579, true, (95413/1000000)⟩, ⟨457, true, (129603/1000000)⟩, ⟨279, true, (136851/500000)⟩, ⟨247, true, (362211/1000000)⟩, ⟨368, true, (799/8000)⟩, ⟨189, true, (126827/500000)⟩, ⟨125, true, (53659/200000)⟩, ⟨139, true, (123921/500000)⟩, ⟨129, true, (53217/500000)⟩, ⟨259, true, (66039/250000)⟩, ⟨157, true, (20351/200000)⟩, ⟨248, true, (101801/500000)⟩, ⟨358, true, (358337/1000000)⟩, ⟨236, true, (51071/250000)⟩, ⟨239, true, (113229/200000)⟩, ⟨137, false, (98297/250000)⟩, ⟨345, true, (358781/1000000)⟩, ⟨128, true, (2627/5000)⟩, ⟨127, true, (14571/62500)⟩, ⟨126, true, (395147/1000000)⟩, ⟨156, true, (81351/200000)⟩, ⟨135, true, (31489/62500)⟩, ⟨347, true, (40263/100000)⟩, ⟨267, false, (415361/1000000)⟩, ⟨238, true, (47603/125000)⟩, ⟨235, true, (17701/25000)⟩, ⟨478, true, (6983/62500)⟩, ⟨237, true, (13051/25000)⟩, ⟨146, false, (196311/500000)⟩, ⟨278, false, (113327/200000)⟩, ⟨237, false, (559269/1000000)⟩, ⟨179, true, (861/8000)⟩, ⟨134, false, (344609/500000)⟩, ⟨234, false, (122397/200000)⟩, ⟨123, true, (59681/125000)⟩, ⟨378, true, (183743/500000)⟩, ⟨489, true, (1/5)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 19, 20, 25, 27, 28, 30, 31, 32, 33, 39, 40, 41, 42, 44, 45, 46, 47, 50, 51, 52, 53, 54, 55, 56, 57, 59, 61, 62, 63, 68, 69, 70, 71, 77, 80, 81, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 158, [43, 25, 11, 31, 19, 1, 27], ⟨269, true, (13793/25000)⟩⟩, ⟨.polynomial 159, [50, 36, 55, 26, 12, 64, 0], ⟨378, false, (22023/50000)⟩⟩, ⟨.polynomial 159, [49, 1, 56, 27, 13, 65, 37], ⟨389, true, (593069/1000000)⟩⟩, ⟨.polynomial 160, [64, 17, 51, 42, 0, 18, 44], ⟨349, true, (608289/1000000)⟩⟩, ⟨.polynomial 161, [61, 40, 8, 27, 38, 33, 48], ⟨278, true, (461549/1000000)⟩⟩, ⟨.polynomial 162, [67, 0, 64, 28, 39, 68, 57], ⟨467, true, (229123/1000000)⟩⟩, ⟨.polynomial 163, [14, 32, 53, 26, 6, 20, 33], ⟨289, true, (382179/500000)⟩⟩, ⟨.polynomial 164, [16, 27, 15, 6, 17, 21, 57], ⟨167, true, (112407/500000)⟩⟩]
def state68 : List Endpoint := [⟨167, true, (112407/500000)⟩, ⟨289, true, (382179/500000)⟩, ⟨467, true, (229123/1000000)⟩, ⟨278, true, (461549/1000000)⟩, ⟨349, true, (608289/1000000)⟩, ⟨389, true, (593069/1000000)⟩, ⟨378, false, (22023/50000)⟩, ⟨269, true, (13793/25000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 165, [71, 4, 1, 70, 7, 69, 53], ⟨689, true, (58487/200000)⟩⟩, ⟨.polynomial 166, [1, 70, 17, 71, 19, 43, 53], ⟨678, true, (48689/250000)⟩⟩, ⟨.polynomial 167, [64, 43, 27, 70, 53, 34, 12], ⟨359, true, (26429/62500)⟩⟩, ⟨.polynomial 168, [14, 30, 17, 57, 32, 11, 61], ⟨135, true, (273891/500000)⟩⟩, ⟨.polynomial 58, [68, 51, 75, 46, 35, 71, 10], ⟨246, true, (119113/500000)⟩⟩, ⟨.polynomial 120, [31, 24, 68, 52, 33, 73, 40], ⟨259, true, (164537/500000)⟩⟩, ⟨.polynomial 169, [43, 25, 31, 53, 34, 61, 64], ⟨137, true, (354197/1000000)⟩⟩, ⟨.polynomial 170, [25, 49, 71, 0, 22, 74, 55], ⟨378, true, (370991/1000000)⟩⟩]
def state69 : List Endpoint := [⟨378, true, (370991/1000000)⟩, ⟨137, true, (354197/1000000)⟩, ⟨259, true, (164537/500000)⟩, ⟨246, true, (119113/500000)⟩, ⟨135, true, (273891/500000)⟩, ⟨359, true, (26429/62500)⟩, ⟨678, true, (48689/250000)⟩, ⟨689, true, (58487/200000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨378, true, (370991/1000000)⟩, ⟨137, true, (354197/1000000)⟩, ⟨259, true, (164537/500000)⟩, ⟨246, true, (119113/500000)⟩, ⟨135, true, (273891/500000)⟩, ⟨359, true, (26429/62500)⟩, ⟨678, true, (48689/250000)⟩, ⟨689, true, (58487/200000)⟩, ⟨467, true, (229123/1000000)⟩, ⟨389, true, (593069/1000000)⟩, ⟨245, true, (294109/500000)⟩, ⟨579, true, (95413/1000000)⟩, ⟨457, true, (129603/1000000)⟩, ⟨368, true, (799/8000)⟩, ⟨189, true, (126827/500000)⟩, ⟨125, true, (53659/200000)⟩, ⟨139, true, (123921/500000)⟩, ⟨129, true, (53217/500000)⟩, ⟨157, true, (20351/200000)⟩, ⟨236, true, (51071/250000)⟩, ⟨239, true, (113229/200000)⟩, ⟨345, true, (358781/1000000)⟩, ⟨127, true, (14571/62500)⟩, ⟨156, true, (81351/200000)⟩, ⟨347, true, (40263/100000)⟩, ⟨267, false, (415361/1000000)⟩, ⟨235, true, (17701/25000)⟩, ⟨478, true, (6983/62500)⟩, ⟨146, false, (196311/500000)⟩, ⟨237, false, (559269/1000000)⟩, ⟨179, true, (861/8000)⟩, ⟨123, true, (59681/125000)⟩, ⟨289, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 10, 13, 21, 28, 29, 32, 33, 34, 35, 36, 38, 41, 42, 44, 46, 48, 50, 51, 53, 54, 56, 58, 59, 62, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 12, [19, 40, 13, 10, 44, 21, 34], ⟨456, true, (64093/250000)⟩⟩, ⟨.polynomial 171, [36, 29, 16, 44, 32, 0, 4], ⟨135, false, (622451/1000000)⟩⟩, ⟨.polynomial 172, [7, 5, 4, 45, 22, 1, 37], ⟨469, true, (367183/1000000)⟩⟩, ⟨.polynomial 104, [32, 31, 4, 6, 25, 46, 34], ⟨467, false, (118883/500000)⟩⟩, ⟨.polynomial 104, [33, 32, 35, 12, 26, 47, 7], ⟨137, false, (371519/1000000)⟩⟩, ⟨.polynomial 104, [36, 13, 6, 8, 27, 48, 34], ⟨146, true, (385243/1000000)⟩⟩, ⟨.polynomial 173, [39, 34, 22, 9, 23, 49, 37], ⟨469, false, (237407/500000)⟩⟩, ⟨.polynomial 173, [38, 4, 23, 10, 24, 50, 35], ⟨239, true, (622103/1000000)⟩⟩]
def state70 : List Endpoint := [⟨239, true, (622103/1000000)⟩, ⟨469, false, (237407/500000)⟩, ⟨146, true, (385243/1000000)⟩, ⟨137, false, (371519/1000000)⟩, ⟨467, false, (118883/500000)⟩, ⟨469, true, (367183/1000000)⟩, ⟨135, false, (622451/1000000)⟩, ⟨456, true, (64093/250000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 174, [3, 1, 38, 51, 24, 16, 2], ⟨379, false, (142257/500000)⟩⟩, ⟨.polynomial 175, [45, 3, 23, 17, 39, 47, 2], ⟨178, true, (218937/1000000)⟩⟩, ⟨.polynomial 176, [36, 49, 25, 34, 41, 22, 8], ⟨247, true, (47343/125000)⟩⟩, ⟨.polynomial 19, [30, 38, 24, 0, 55, 35, 7], ⟨238, true, (412573/1000000)⟩⟩, ⟨.polynomial 177, [44, 10, 0, 49, 21, 27, 4], ⟨158, false, (111907/200000)⟩⟩, ⟨.polynomial 21, [4, 0, 13, 50, 49, 17, 22], ⟨157, false, (124353/1000000)⟩⟩, ⟨.polynomial 178, [20, 51, 50, 37, 21, 32, 1], ⟨679, true, (153157/1000000)⟩⟩, ⟨.polynomial 179, [46, 26, 31, 60, 32, 57, 1], ⟨239, true, (315643/500000)⟩⟩]
def state71 : List Endpoint := [⟨239, true, (315643/500000)⟩, ⟨679, true, (153157/1000000)⟩, ⟨157, false, (124353/1000000)⟩, ⟨158, false, (111907/200000)⟩, ⟨238, true, (412573/1000000)⟩, ⟨247, true, (47343/125000)⟩, ⟨178, true, (218937/1000000)⟩, ⟨379, false, (142257/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨239, true, (315643/500000)⟩, ⟨679, true, (153157/1000000)⟩, ⟨238, true, (412573/1000000)⟩, ⟨178, true, (218937/1000000)⟩, ⟨137, false, (371519/1000000)⟩, ⟨678, true, (48689/250000)⟩, ⟨389, true, (593069/1000000)⟩, ⟨127, true, (14571/62500)⟩, ⟨267, false, (415361/1000000)⟩, ⟨179, true, (861/8000)⟩, ⟨289, false, (220/251)⟩, ⟨367, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 4, 6, 11, 22, 25, 38, 41, 46, 48, 57] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 180, [10, 4, 2, 9, 0, 3, 7], ⟨389, false, (613459/1000000)⟩⟩, ⟨.polynomial 180, [3, 10, 7, 8, 1, 4, 5], ⟨289, true, (863699/1000000)⟩⟩, ⟨.polynomial 181, [1, 10, 0, 13, 2, 7, 3], ⟨238, false, (336493/1000000)⟩⟩]
def state72 : List Endpoint := [⟨238, false, (336493/1000000)⟩, ⟨289, true, (863699/1000000)⟩, ⟨389, false, (613459/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRpmmmp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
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
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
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
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  exact false_of_endpoints (index := areaIndex (2,3,8))
    (l := 5) (u := 0) (low := (412573/1000000)) (high := (336493/1000000))
    hstate72 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : False := by
  have hbox := BoundsRpmmmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmmpmmp
