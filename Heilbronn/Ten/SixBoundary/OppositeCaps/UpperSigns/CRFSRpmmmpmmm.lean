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

/-! The scalar contradiction of the CR/FS route Rpmmmpmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmmpmmm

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

def facts : List SFact := [Bracket.fact (8,9,7) false, Bracket.fact (3,5,7) true, Bracket.fact (6,9,8) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,9,0) true, Bracket.fact (5,6,2) false, Bracket.fact (6,9,4) false, Bracket.fact (7,2,4) true, Bracket.fact (7,2,9) false, Bracket.fact (6,2,1) false, Bracket.fact (6,2,9) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (6,0,4) false, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) false, Bracket.fact (2,6,8) false] ++ base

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
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) false :: Bracket.fact (2,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb18 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,2,4) true) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 3, false, true⟩, ⟨4, .central false, .hull 2, .hull 5, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht10 (by rfl)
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

def seeds : List Endpoint := [⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨358, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (332981149811/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (2,1,9) false (332981149811/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((332981149811/605000000000))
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
    cap_seed hs (2,5,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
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
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,5,1,6,8⟩
def clause : Clause := [[(-1,[125, 268]), (-1,[256, 128]), (1,[258, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,0,2,5,8⟩
def clause : Clause := [[(-1,[24, 458]), (-1,[45, 248]), (1,[48, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (-1,[124, 347]), (1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,2,6,7,8⟩
def clause : Clause := [[(1,[256, 578]), (-1,[257, 568]), (-1,[258, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨6,0,2,5,8⟩
def clause : Clause := [[(1,[26, 568]), (-1,[56, 268]), (-1,[68, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(-1,[245, 68]), (-1,[458, 26]), (1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 7 2 4 5 8
def clause : Clause := [[(1,[245, 78]), (-1,[458, 27]), (-1,[258, 47]), (-1,[248, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 5 3 4 1 7
def clause : Clause := [[(-1,[134, 257]), (-1,[147, 235]), (1,[137, 245]), (-1,[347, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 5 4 1 7 8
def clause : Clause := [[(-1,[147, 258]), (1,[178, 245]), (-1,[478, 125]), (-1,[148, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (-1,[357, 14]), (-1,[57, 134]), (1,[37, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 1 2 5 6 7
def clause : Clause := [[(-1,[256, 147]), (-1,[567, 124]), (1,[267, 145]), (-1,[257, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 7 9 2 5 1 8
def clause : Clause := [[(-1,[125, 789]), (1,[158, 279]), (-1,[128, 579]), (-1,[258, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(1,[256]), (-1,[267]), (-1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.supportPent (2,0,1,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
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
def terms : SignedPoly := earSupportTerms (8,4,5,0,2) true (23716/15625)
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def terms : SignedPoly := earSupportTerms (2,3,4,9,1) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (2,5,6) 7
def clause : Clause := [[(1,[256]), (-1,[257]), (-1,[567]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [[(1,[25, 18]), (-1,[12, 58]), (-1,[28, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨2,0,5,1,8⟩
def clause : Clause := [[(1,[25, 128]), (-1,[12, 258]), (-1,[28, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨2,0,5,6,8⟩
def clause : Clause := [[(-1,[25, 268]), (1,[26, 258]), (-1,[28, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨3,2,4,6,7⟩
def clause : Clause := [[(-1,[234, 367]), (1,[236, 347]), (-1,[237, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨4,2,1,7,8⟩
def clause : Clause := [[(-1,[124, 478]), (1,[247, 148]), (-1,[248, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨5,2,1,6,7⟩
def clause : Clause := [[(-1,[125, 567]), (1,[256, 157]), (-1,[257, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 2 5 0 3 4 7
def clause : Clause := [[(-1,[34, 257]), (-1,[347, 25]), (-1,[47, 235]), (1,[37, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 2 8 0 3 6 7
def clause : Clause := [[(1,[36, 278]), (-1,[367, 28]), (-1,[67, 238]), (-1,[37, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 3 7 0 2 6 8
def clause : Clause := [[(1,[26, 378]), (-1,[268, 37]), (-1,[68, 237]), (-1,[28, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 6 9 2 3 5 1
def clause : Clause := [[(-1,[235, 169]), (1,[135, 269]), (-1,[125, 369]), (-1,[123, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.supportPent (2,1,9,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨5,2,4,6,7⟩
def clause : Clause := [[(-1,[245, 567]), (1,[256, 457]), (-1,[257, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨8,0,2,5,6⟩
def clause : Clause := [[(1,[28, 568]), (-1,[58, 268]), (-1,[68, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨8,2,4,5,1⟩
def clause : Clause := [[(-1,[248, 158]), (1,[258, 148]), (-1,[128, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.supportPent (8,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨5,2,3,4,8⟩
def clause : Clause := [[(-1,[235, 458]), (-1,[245, 358]), (1,[258, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 3 6 2 4 1 7
def clause : Clause := [[(-1,[124, 367]), (-1,[147, 236]), (-1,[127, 346]), (1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 1 6 2 4 5 8
def clause : Clause := [[(-1,[245, 168]), (-1,[458, 126]), (1,[258, 146]), (-1,[248, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨8,0,2,4,5⟩
def clause : Clause := [[(-1,[28, 458]), (1,[48, 258]), (-1,[58, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.supportPent (8,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmp.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,7,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C27.terms (by simpa [C27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C28.terms (by
      have h := p.upper_area.1
      norm_num [C28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 8 4 5 0 2 true (38/125) (66/125) (2/5) (23716/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,0,2) true (2/5) (556731883/3465055000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (5,0,2) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 5 0 2 false
              [(1,[0, 1]), (-1,[0, 4]), (-1,[1])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]))) (by decide +kernel),
    ear_support_clause hs 2 3 4 9 1 true (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,9) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,1,9,7,8) false (by decide +kernel) (by decide +kernel),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C67.terms (by
      have h := p.upper_area.2
      norm_num [C67.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 46, 26], ⟨256, false, (65333/100000)⟩⟩, ⟨.polynomial 0, [10, 52, 47], ⟨568, false, (46733/100000)⟩⟩, ⟨.polynomial 1, [80, 55, 78, 57, 10], ⟨24, true, (85997/500000)⟩⟩, ⟨.polynomial 2, [55, 49, 54, 51, 12], ⟨126, true, (120577/1000000)⟩⟩, ⟨.polynomial 3, [1, 38, 75, 57, 15], ⟨48, true, (67997/500000)⟩⟩, ⟨.polynomial 4, [60, 49, 59, 50, 19], ⟨146, true, (11961/100000)⟩⟩, ⟨.polynomial 5, [65, 39, 61, 49, 11], ⟨247, true, (164701/1000000)⟩⟩, ⟨.polynomial 6, [62, 41, 60, 43, 18], ⟨148, true, (170017/1000000)⟩⟩]
def state0 : List Endpoint := [⟨148, true, (170017/1000000)⟩, ⟨247, true, (164701/1000000)⟩, ⟨146, true, (11961/100000)⟩, ⟨48, true, (67997/500000)⟩, ⟨126, true, (120577/1000000)⟩, ⟨24, true, (85997/500000)⟩, ⟨568, false, (46733/100000)⟩, ⟨256, false, (65333/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [58, 34, 57, 35, 7], ⟨578, true, (112027/1000000)⟩⟩, ⟨.polynomial 8, [76, 55, 70, 60, 7], ⟨26, true, (111043/1000000)⟩⟩, ⟨.polynomial 9, [66, 71, 44, 0, 63, 77, 19], ⟨46, true, (135959/1000000)⟩⟩, ⟨.polynomial 10, [45, 88, 60, 80, 64, 77, 22], ⟨78, true, (71839/500000)⟩⟩, ⟨.polynomial 11, [57, 62, 45, 70, 55, 64, 23], ⟨137, true, (49097/250000)⟩⟩, ⟨.polynomial 12, [46, 62, 43, 65, 5, 63, 24], ⟨178, true, (75157/500000)⟩⟩, ⟨.polynomial 13, [88, 47, 55, 84, 80, 59, 16], ⟨37, true, (152177/1000000)⟩⟩, ⟨.polynomial 14, [73, 48, 56, 70, 65, 60, 17], ⟨237, true, (18223/100000)⟩⟩]
def state1 : List Endpoint := [⟨237, true, (18223/100000)⟩, ⟨37, true, (152177/1000000)⟩, ⟨178, true, (75157/500000)⟩, ⟨137, true, (49097/250000)⟩, ⟨78, true, (71839/500000)⟩, ⟨46, true, (135959/1000000)⟩, ⟨26, true, (111043/1000000)⟩, ⟨578, true, (112027/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [67, 49, 43, 71, 66, 10, 18], ⟨267, true, (132981/1000000)⟩⟩, ⟨.polynomial 16, [69, 37, 65, 42, 66, 39, 18], ⟨279, true, (67823/500000)⟩⟩, ⟨.polynomial 17, [8, 79, 64], ⟨28, true, (297043/1000000)⟩⟩, ⟨.polynomial 18, [91, 8, 63], ⟨34, true, (321959/1000000)⟩⟩, ⟨.polynomial 19, [86, 8, 11], ⟨58, true, (69741/200000)⟩⟩, ⟨.polynomial 20, [5, 71, 62], ⟨235, true, (36823/100000)⟩⟩, ⟨.polynomial 20, [35, 6, 72], ⟨357, false, (477759/1000000)⟩⟩, ⟨.polynomial 21, [16, 73, 58], ⟨245, true, (350701/1000000)⟩⟩]
def state2 : List Endpoint := [⟨245, true, (350701/1000000)⟩, ⟨357, false, (477759/1000000)⟩, ⟨235, true, (36823/100000)⟩, ⟨58, true, (69741/200000)⟩, ⟨34, true, (321959/1000000)⟩, ⟨28, true, (297043/1000000)⟩, ⟨279, true, (67823/500000)⟩, ⟨267, true, (132981/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [74, 7, 51], ⟨256, true, (318981/1000000)⟩⟩, ⟨.polynomial 23, [75, 34, 16], ⟨278, false, (634303/1000000)⟩⟩, ⟨.polynomial 24, [22, 72, 50], ⟨128, true, (306577/1000000)⟩⟩, ⟨.polynomial 25, [8, 1], ⟨27, true, (112863/1000000)⟩⟩, ⟨.polynomial 26, [65, 5], ⟨358, true, (74351/500000)⟩⟩, ⟨.polynomial 27, [88], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 28, [66], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,5, false⟩, [49, 77, 92, 21, 110, 40], ⟨256, false, (542139/1000000)⟩⟩]
def state3 : List Endpoint := [⟨256, false, (542139/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨358, true, (74351/500000)⟩, ⟨27, true, (112863/1000000)⟩, ⟨128, true, (306577/1000000)⟩, ⟨278, false, (634303/1000000)⟩, ⟨256, true, (318981/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [50, 78, 93, 22, 11, 81], ⟨568, true, (6739/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [51, 79, 94, 23, 93, 15, 53], ⟨679, true, (9989/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [51, 75, 100, 19, 29, 76, 68], ⟨478, true, (97561/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [51, 74, 96, 107, 104, 78, 0], ⟨467, true, (12379/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [52, 75, 97, 108, 99, 23, 22], ⟨167, true, (23793/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [52, 72, 103, 106, 18, 90, 86], ⟨278, true, (168683/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [53, 73, 104, 107, 99, 69, 5], ⟨678, true, (25793/250000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 2,4, true⟩, [7, 66, 22, 89, 50, 93], ⟨247, false, (218659/500000)⟩⟩]
def state4 : List Endpoint := [⟨247, false, (218659/500000)⟩, ⟨678, true, (25793/250000)⟩, ⟨278, true, (168683/500000)⟩, ⟨167, true, (23793/200000)⟩, ⟨467, true, (12379/100000)⟩, ⟨478, true, (97561/1000000)⟩, ⟨679, true, (9989/100000)⟩, ⟨568, true, (6739/40000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨247, false, (218659/500000)⟩, ⟨678, true, (25793/250000)⟩, ⟨278, true, (168683/500000)⟩, ⟨167, true, (23793/200000)⟩, ⟨467, true, (12379/100000)⟩, ⟨679, true, (9989/100000)⟩, ⟨568, true, (6739/40000)⟩, ⟨256, false, (542139/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨358, true, (74351/500000)⟩, ⟨27, true, (112863/1000000)⟩, ⟨128, true, (306577/1000000)⟩, ⟨256, true, (318981/1000000)⟩, ⟨245, true, (350701/1000000)⟩, ⟨235, true, (36823/100000)⟩, ⟨34, true, (321959/1000000)⟩, ⟨28, true, (297043/1000000)⟩, ⟨267, true, (132981/1000000)⟩, ⟨78, true, (71839/500000)⟩, ⟨46, true, (135959/1000000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨358, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (332981149811/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 20, 21, 23, 28, 29, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 71, 72, 73, 74, 75, 78, 79, 80, 81, 82, 84, 85, 86, 87, 89, 90, 92, 93, 94, 95, 97, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 113, 114, 115, 118, 119, 120] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,6,5), 7, 4,8, true⟩, [7, 44, 18, 62, 64, 50, 47], ⟨478, true, (62453/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,8, true⟩, [8, 45, 19, 63, 62, 7], ⟨578, true, (147951/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,1, true⟩, [31, 0, 4, 64, 65, 14], ⟨127, true, (67473/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,8, true⟩, [32, 1, 5, 65, 32], ⟨278, false, (598379/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [33, 2, 6, 66, 38, 30, 60], ⟨347, false, (542629/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,5, true⟩, [34, 3, 7, 67, 38, 15], ⟨357, false, (175209/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,8, true⟩, [35, 4, 8, 68, 38, 30], ⟨378, false, (97349/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [2, 11, 61, 64, 16, 73, 4], ⟨126, true, (217421/1000000)⟩⟩]
def state5 : List Endpoint := [⟨126, true, (217421/1000000)⟩, ⟨378, false, (97349/200000)⟩, ⟨357, false, (175209/500000)⟩, ⟨347, false, (542629/1000000)⟩, ⟨278, false, (598379/1000000)⟩, ⟨127, true, (67473/500000)⟩, ⟨578, true, (147951/1000000)⟩, ⟨478, true, (62453/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [1, 9, 61, 62, 92, 19, 25], ⟨26, true, (6789/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [32, 55, 58, 60, 29, 84, 81], ⟨67, true, (64997/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [33, 56, 59, 61, 78, 25, 19], ⟨237, true, (293417/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [34, 57, 60, 62, 76, 24, 3], ⟨267, true, (9351/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [35, 58, 61, 63, 76, 73, 24], ⟨278, true, (350509/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [36, 59, 62, 64, 60, 19, 55], ⟨678, true, (52597/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [35, 52, 57, 12, 97, 31, 95], ⟨27, true, (128693/1000000)⟩⟩, ⟨.polynomial 29, [79, 51], ⟨48, true, (86599/500000)⟩⟩]
def state6 : List Endpoint := [⟨48, true, (86599/500000)⟩, ⟨27, true, (128693/1000000)⟩, ⟨678, true, (52597/500000)⟩, ⟨278, true, (350509/1000000)⟩, ⟨267, true, (9351/62500)⟩, ⟨237, true, (293417/1000000)⟩, ⟨67, true, (64997/500000)⟩, ⟨26, true, (6789/50000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 30, [25, 43], ⟨239, true, (97989/500000)⟩⟩, ⟨.polynomial 31, [8, 86, 76], ⟨28, true, (16089/50000)⟩⟩, ⟨.polynomial 32, [92, 8, 62], ⟨56, true, (157997/500000)⟩⟩, ⟨.polynomial 33, [93, 38, 17], ⟨58, true, (384629/1000000)⟩⟩, ⟨.polynomial 34, [9, 82, 75], ⟨235, true, (479417/1000000)⟩⟩, ⟨.polynomial 35, [83, 9, 65], ⟨256, true, (5244/15625)⟩⟩, ⟨.polynomial 36, [14, 81, 64], ⟨128, true, (403421/1000000)⟩⟩, ⟨.polynomial 37, [80, 77, 27], ⟨347, true, (30979/100000)⟩⟩]
def state7 : List Endpoint := [⟨347, true, (30979/100000)⟩, ⟨128, true, (403421/1000000)⟩, ⟨256, true, (5244/15625)⟩, ⟨235, true, (479417/1000000)⟩, ⟨58, true, (384629/1000000)⟩, ⟨56, true, (157997/500000)⟩, ⟨28, true, (16089/50000)⟩, ⟨239, true, (97989/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 38, [78, 77, 10], ⟨378, true, (145597/500000)⟩⟩, ⟨.polynomial 39, [71, 69, 28], ⟨156, true, (60993/200000)⟩⟩, ⟨.polynomial 40, [70, 69, 31], ⟨569, true, (28589/100000)⟩⟩, ⟨.polynomial 41, [109, 7, 9, 103, 64], ⟨18, true, (95211/1000000)⟩⟩, ⟨.polynomial 42, [110, 89, 10, 91, 56], ⟨25, true, (21651/125000)⟩⟩, ⟨.polynomial 43, [0, 88, 11, 7, 58], ⟨26, true, (147859/1000000)⟩⟩, ⟨.polynomial 44, [98, 84, 19, 87, 25], ⟨236, true, (19621/200000)⟩⟩, ⟨.polynomial 5, [99, 80, 97, 7, 39], ⟨247, true, (109173/500000)⟩⟩]
def state8 : List Endpoint := [⟨247, true, (109173/500000)⟩, ⟨236, true, (19621/200000)⟩, ⟨26, true, (147859/1000000)⟩, ⟨25, true, (21651/125000)⟩, ⟨18, true, (95211/1000000)⟩, ⟨569, true, (28589/100000)⟩, ⟨156, true, (60993/200000)⟩, ⟨378, true, (145597/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [98, 31, 96, 81, 32], ⟨148, true, (180553/1000000)⟩⟩, ⟨.polynomial 46, [96, 77, 95, 7, 40], ⟨157, true, (95409/1000000)⟩⟩, ⟨.polynomial 9, [48, 103, 84, 4, 98, 15, 63], ⟨46, true, (4007/25000)⟩⟩, ⟨.polynomial 10, [85, 20, 96, 112, 99, 109, 66], ⟨78, true, (148489/1000000)⟩⟩, ⟨.polynomial 47, [52, 98, 12, 7, 113, 15, 67], ⟨37, true, (11611/62500)⟩⟩, ⟨.polynomial 11, [95, 99, 86, 16, 13, 100, 68], ⟨137, true, (234611/1000000)⟩⟩, ⟨.polynomial 12, [87, 99, 37, 101, 5, 100, 69], ⟨178, true, (3267/20000)⟩⟩, ⟨.polynomial 48, [93, 21, 29, 106, 2, 98, 35], ⟨36, true, (99087/1000000)⟩⟩]
def state9 : List Endpoint := [⟨36, true, (99087/1000000)⟩, ⟨178, true, (3267/20000)⟩, ⟨137, true, (234611/1000000)⟩, ⟨37, true, (11611/62500)⟩, ⟨78, true, (148489/1000000)⟩, ⟨46, true, (4007/25000)⟩, ⟨157, true, (95409/1000000)⟩, ⟨148, true, (180553/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨36, true, (99087/1000000)⟩, ⟨178, true, (3267/20000)⟩, ⟨137, true, (234611/1000000)⟩, ⟨37, true, (11611/62500)⟩, ⟨78, true, (148489/1000000)⟩, ⟨46, true, (4007/25000)⟩, ⟨157, true, (95409/1000000)⟩, ⟨247, true, (109173/500000)⟩, ⟨236, true, (19621/200000)⟩, ⟨25, true, (21651/125000)⟩, ⟨18, true, (95211/1000000)⟩, ⟨569, true, (28589/100000)⟩, ⟨378, true, (145597/500000)⟩, ⟨347, true, (30979/100000)⟩, ⟨128, true, (403421/1000000)⟩, ⟨256, true, (5244/15625)⟩, ⟨235, true, (479417/1000000)⟩, ⟨56, true, (157997/500000)⟩, ⟨28, true, (16089/50000)⟩, ⟨239, true, (97989/500000)⟩, ⟨48, true, (86599/500000)⟩, ⟨678, true, (52597/500000)⟩, ⟨278, true, (350509/1000000)⟩, ⟨267, true, (9351/62500)⟩, ⟨237, true, (293417/1000000)⟩, ⟨378, false, (97349/200000)⟩, ⟨357, false, (175209/500000)⟩, ⟨278, false, (598379/1000000)⟩, ⟨578, true, (147951/1000000)⟩, ⟨478, true, (62453/500000)⟩, ⟨167, true, (23793/200000)⟩, ⟨123, true, (279/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨358, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (332981149811/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 29, 33, 34, 36, 38, 39, 43, 49, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 113, 114, 116, 117, 118, 119, 120, 121, 122, 124] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 49, [69, 3, 78, 24, 18, 64, 25], ⟨26, true, (76519/500000)⟩⟩, ⟨.polynomial 50, [17, 53, 74, 63, 32, 12, 37], ⟨269, true, (84263/500000)⟩⟩, ⟨.polynomial 16, [75, 51, 16, 56, 73, 53, 35], ⟨279, true, (18679/125000)⟩⟩, ⟨.polynomial 17, [2, 81, 72], ⟨28, true, (169519/500000)⟩⟩, ⟨.polynomial 18, [4, 9, 71], ⟨34, true, (352367/1000000)⟩⟩, ⟨.polynomial 19, [87, 9, 33], ⟨58, true, (1217/3125)⟩⟩, ⟨.polynomial 51, [14, 81, 73], ⟨234, true, (56821/200000)⟩⟩, ⟨.polynomial 21, [14, 79, 68], ⟨245, true, (202173/500000)⟩⟩]
def state10 : List Endpoint := [⟨245, true, (202173/500000)⟩, ⟨234, true, (56821/200000)⟩, ⟨58, true, (1217/3125)⟩, ⟨34, true, (352367/1000000)⟩, ⟨28, true, (169519/500000)⟩, ⟨279, true, (18679/125000)⟩, ⟨269, true, (84263/500000)⟩, ⟨26, true, (76519/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 52, [77, 6, 58], ⟨289, true, (177263/500000)⟩⟩, ⟨.polynomial 53, [70, 68, 15], ⟨145, true, (281409/1000000)⟩⟩, ⟨.polynomial 54, [16, 65, 40], ⟨156, true, (153687/500000)⟩⟩, ⟨.polynomial 55, [25, 38], ⟨127, true, (167449/1000000)⟩⟩, ⟨.polynomial 26, [24, 38], ⟨358, true, (23931/125000)⟩⟩, ⟨.polynomial 27, [6], ⟨123, true, (56821/200000)⟩⟩, ⟨.polynomial 28, [4], ⟨134, false, (718591/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,5, false⟩, [62, 84, 93, 14, 24, 55], ⟨256, false, (540113/1000000)⟩⟩]
def state11 : List Endpoint := [⟨256, false, (540113/1000000)⟩, ⟨134, false, (718591/1000000)⟩, ⟨123, true, (56821/200000)⟩, ⟨358, true, (23931/125000)⟩, ⟨127, true, (167449/1000000)⟩, ⟨156, true, (153687/500000)⟩, ⟨145, true, (281409/1000000)⟩, ⟨289, true, (177263/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [63, 85, 94, 15, 101, 8, 76], ⟨456, true, (86679/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [64, 86, 95, 16, 11, 88], ⟨568, true, (175057/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [64, 81, 96, 18, 102, 31, 47], ⟨467, true, (1669/12500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [65, 82, 97, 19, 99, 21, 20], ⟨167, true, (127991/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 4,5, false⟩, [4, 75, 43, 92, 12, 3], ⟨457, true, (6217/62500)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 4,8, true⟩, [5, 76, 44, 93, 95, 81, 78], ⟨478, true, (62513/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,1, false⟩, [6, 77, 45, 94, 95, 11], ⟨157, true, (96181/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,8, true⟩, [7, 78, 46, 95, 94, 5], ⟨578, true, (149639/1000000)⟩⟩]
def state12 : List Endpoint := [⟨578, true, (149639/1000000)⟩, ⟨157, true, (96181/1000000)⟩, ⟨478, true, (62513/500000)⟩, ⟨457, true, (6217/62500)⟩, ⟨167, true, (127991/1000000)⟩, ⟨467, true, (1669/12500)⟩, ⟨568, true, (175057/1000000)⟩, ⟨456, true, (86679/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 0,2, false⟩, [64, 6, 93, 39, 33, 20], ⟨26, true, (3869/25000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [65, 7, 94, 40, 114, 108, 35], ⟨16, true, (23471/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,8, true⟩, [66, 2, 48, 98, 66], ⟨278, false, (596691/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [67, 3, 49, 99, 72, 64, 93], ⟨347, false, (135327/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,5, true⟩, [68, 4, 50, 100, 72, 15], ⟨357, false, (33389/100000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,8, true⟩, [69, 5, 51, 101, 72, 64], ⟨378, false, (486459/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [2, 11, 94, 97, 23, 54], ⟨236, true, (99221/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [3, 12, 95, 98, 17, 107, 19], ⟨126, true, (60093/250000)⟩⟩]
def state13 : List Endpoint := [⟨126, true, (60093/250000)⟩, ⟨236, true, (99221/1000000)⟩, ⟨378, false, (486459/1000000)⟩, ⟨357, false, (33389/100000)⟩, ⟨347, false, (135327/250000)⟩, ⟨278, false, (596691/1000000)⟩, ⟨16, true, (23471/250000)⟩, ⟨26, true, (3869/25000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨126, true, (60093/250000)⟩, ⟨236, true, (99221/1000000)⟩, ⟨378, false, (486459/1000000)⟩, ⟨357, false, (33389/100000)⟩, ⟨347, false, (135327/250000)⟩, ⟨278, false, (596691/1000000)⟩, ⟨16, true, (23471/250000)⟩, ⟨26, true, (3869/25000)⟩, ⟨578, true, (149639/1000000)⟩, ⟨157, true, (96181/1000000)⟩, ⟨478, true, (62513/500000)⟩, ⟨457, true, (6217/62500)⟩, ⟨167, true, (127991/1000000)⟩, ⟨467, true, (1669/12500)⟩, ⟨568, true, (175057/1000000)⟩, ⟨456, true, (86679/500000)⟩, ⟨256, false, (540113/1000000)⟩, ⟨134, false, (718591/1000000)⟩, ⟨123, true, (56821/200000)⟩, ⟨289, true, (177263/500000)⟩, ⟨234, true, (56821/200000)⟩, ⟨58, true, (1217/3125)⟩, ⟨34, true, (352367/1000000)⟩, ⟨279, true, (18679/125000)⟩, ⟨178, true, (3267/20000)⟩, ⟨46, true, (4007/25000)⟩, ⟨247, true, (109173/500000)⟩, ⟨18, true, (95211/1000000)⟩, ⟨128, true, (403421/1000000)⟩, ⟨256, true, (5244/15625)⟩, ⟨235, true, (479417/1000000)⟩, ⟨56, true, (157997/500000)⟩, ⟨239, true, (97989/500000)⟩, ⟨48, true, (86599/500000)⟩, ⟨678, true, (52597/500000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨358, false, (31657/55000)⟩, ⟨129, false, (332981149811/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 23, 25, 26, 27, 29, 33, 37, 39, 42, 46, 47, 48, 49, 51, 52, 53, 64, 65, 66, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 118, 119, 120, 121, 122] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 2,9, true⟩, [2, 34, 61, 62, 32, 23, 19], ⟨269, true, (99353/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [38, 10, 60, 12, 26, 32, 7], ⟨67, true, (70433/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [39, 11, 61, 13, 35, 23, 29], ⟨78, true, (155783/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [40, 12, 62, 14, 23, 33, 21], ⟨237, true, (157831/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [41, 13, 63, 15, 77, 33, 4], ⟨267, true, (157669/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [42, 14, 64, 16, 77, 74, 33], ⟨278, true, (91889/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [43, 15, 65, 17, 63, 20, 59], ⟨678, true, (53129/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [42, 57, 61, 15, 87, 34, 84], ⟨17, true, (9329/100000)⟩⟩]
def state14 : List Endpoint := [⟨17, true, (9329/100000)⟩, ⟨678, true, (53129/500000)⟩, ⟨278, true, (91889/250000)⟩, ⟨267, true, (157669/1000000)⟩, ⟨237, true, (157831/500000)⟩, ⟨78, true, (155783/1000000)⟩, ⟨67, true, (70433/500000)⟩, ⟨269, true, (99353/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 30, [26, 47], ⟨239, true, (49891/250000)⟩⟩, ⟨.polynomial 31, [16, 85, 76], ⟨28, true, (8519/25000)⟩⟩, ⟨.polynomial 32, [89, 8, 65], ⟨56, true, (163433/500000)⟩⟩, ⟨.polynomial 33, [90, 8, 19], ⟨58, true, (199211/500000)⟩⟩, ⟨.polynomial 56, [13, 85, 77], ⟨234, true, (285221/1000000)⟩⟩, ⟨.polynomial 34, [9, 83, 76], ⟨235, true, (250831/500000)⟩⟩, ⟨.polynomial 57, [40, 84, 25], ⟨245, true, (205409/500000)⟩⟩, ⟨.polynomial 35, [85, 10, 70], ⟨256, true, (343669/1000000)⟩⟩]
def state15 : List Endpoint := [⟨256, true, (343669/1000000)⟩, ⟨245, true, (205409/500000)⟩, ⟨235, true, (250831/500000)⟩, ⟨234, true, (285221/1000000)⟩, ⟨58, true, (199211/500000)⟩, ⟨56, true, (163433/500000)⟩, ⟨28, true, (8519/25000)⟩, ⟨239, true, (49891/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 36, [16, 83, 69], ⟨128, true, (106593/250000)⟩⟩, ⟨.polynomial 58, [84, 16, 68], ⟨289, true, (192353/500000)⟩⟩, ⟨.polynomial 37, [83, 80, 31], ⟨347, true, (1997/6250)⟩⟩, ⟨.polynomial 38, [81, 80, 12], ⟨378, true, (146129/500000)⟩⟩, ⟨.polynomial 39, [29, 75, 32], ⟨156, true, (79293/250000)⟩⟩, ⟨.polynomial 59, [30, 29, 45], ⟨158, true, (40917/100000)⟩⟩, ⟨.polynomial 41, [107, 10, 12, 102, 71], ⟨18, true, (24907/250000)⟩⟩, ⟨.polynomial 42, [108, 92, 13, 94, 63], ⟨25, true, (178889/1000000)⟩⟩]
def state16 : List Endpoint := [⟨25, true, (178889/1000000)⟩, ⟨18, true, (24907/250000)⟩, ⟨158, true, (40917/100000)⟩, ⟨156, true, (79293/250000)⟩, ⟨378, true, (146129/500000)⟩, ⟨347, true, (1997/6250)⟩, ⟨289, true, (192353/500000)⟩, ⟨128, true, (106593/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 43, [0, 91, 14, 8, 65], ⟨26, true, (159347/1000000)⟩⟩, ⟨.polynomial 44, [12, 87, 21, 90, 29], ⟨236, true, (20647/200000)⟩⟩, ⟨.polynomial 5, [13, 85, 100, 7, 43], ⟨247, true, (225629/1000000)⟩⟩, ⟨.polynomial 60, [12, 82, 97, 42, 43], ⟨457, true, (100587/1000000)⟩⟩, ⟨.polynomial 46, [99, 83, 98, 7, 44], ⟨157, true, (97869/1000000)⟩⟩, ⟨.polynomial 61, [17, 96, 105, 98, 77], ⟨568, true, (44127/250000)⟩⟩, ⟨.polynomial 62, [102, 8, 13, 90, 71], ⟨148, true, (91627/500000)⟩⟩, ⟨.polynomial 9, [16, 107, 91, 6, 103, 20, 72], ⟨46, true, (42957/250000)⟩⟩]
def state17 : List Endpoint := [⟨46, true, (42957/250000)⟩, ⟨148, true, (91627/500000)⟩, ⟨568, true, (44127/250000)⟩, ⟨157, true, (97869/1000000)⟩, ⟨457, true, (100587/1000000)⟩, ⟨247, true, (225629/1000000)⟩, ⟨236, true, (20647/200000)⟩, ⟨26, true, (159347/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨46, true, (42957/250000)⟩, ⟨148, true, (91627/500000)⟩, ⟨568, true, (44127/250000)⟩, ⟨157, true, (97869/1000000)⟩, ⟨457, true, (100587/1000000)⟩, ⟨247, true, (225629/1000000)⟩, ⟨236, true, (20647/200000)⟩, ⟨25, true, (178889/1000000)⟩, ⟨18, true, (24907/250000)⟩, ⟨378, true, (146129/500000)⟩, ⟨347, true, (1997/6250)⟩, ⟨289, true, (192353/500000)⟩, ⟨128, true, (106593/250000)⟩, ⟨235, true, (250831/500000)⟩, ⟨234, true, (285221/1000000)⟩, ⟨56, true, (163433/500000)⟩, ⟨28, true, (8519/25000)⟩, ⟨239, true, (49891/250000)⟩, ⟨17, true, (9329/100000)⟩, ⟨678, true, (53129/500000)⟩, ⟨278, true, (91889/250000)⟩, ⟨237, true, (157831/500000)⟩, ⟨67, true, (70433/500000)⟩, ⟨378, false, (486459/1000000)⟩, ⟨357, false, (33389/100000)⟩, ⟨278, false, (596691/1000000)⟩, ⟨478, true, (62513/500000)⟩, ⟨167, true, (127991/1000000)⟩, ⟨467, true, (1669/12500)⟩, ⟨134, false, (718591/1000000)⟩, ⟨123, true, (56821/200000)⟩, ⟨34, true, (352367/1000000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨358, false, (31657/55000)⟩, ⟨129, false, (332981149811/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 8, 9, 12, 13, 14, 15, 18, 19, 21, 22, 23, 24, 25, 26, 28, 30, 34, 35, 37, 42, 44, 45, 49, 50, 54, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 47, [31, 67, 10, 7, 78, 13, 40], ⟨37, true, (98973/500000)⟩⟩, ⟨.polynomial 11, [64, 68, 57, 14, 11, 69, 41], ⟨137, true, (241151/1000000)⟩⟩, ⟨.polynomial 12, [58, 68, 28, 70, 3, 69, 42], ⟨178, true, (81879/500000)⟩⟩, ⟨.polynomial 48, [62, 19, 25, 75, 2, 67, 28], ⟨36, true, (105917/1000000)⟩⟩, ⟨.polynomial 49, [68, 3, 77, 25, 20, 63, 27], ⟨26, true, (32667/200000)⟩⟩, ⟨.polynomial 63, [19, 32, 76, 64, 35, 33, 34], ⟨267, true, (79259/500000)⟩⟩, ⟨.polynomial 16, [74, 53, 18, 57, 72, 55, 39], ⟨279, true, (6079/40000)⟩⟩, ⟨.polynomial 17, [2, 80, 71], ⟨28, true, (69867/200000)⟩⟩]
def state18 : List Endpoint := [⟨28, true, (69867/200000)⟩, ⟨279, true, (6079/40000)⟩, ⟨267, true, (79259/500000)⟩, ⟨26, true, (32667/200000)⟩, ⟨36, true, (105917/1000000)⟩, ⟨178, true, (81879/500000)⟩, ⟨137, true, (241151/1000000)⟩, ⟨37, true, (98973/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 18, [4, 8, 70], ⟨34, true, (74149/200000)⟩⟩, ⟨.polynomial 64, [87, 85, 13], ⟨45, true, (286587/1000000)⟩⟩, ⟨.polynomial 51, [16, 80, 72], ⟨234, true, (57847/200000)⟩⟩, ⟨.polynomial 21, [16, 78, 15], ⟨245, true, (26201/62500)⟩⟩, ⟨.polynomial 22, [79, 6, 64], ⟨256, true, (172259/500000)⟩⟩, ⟨.polynomial 65, [73, 11, 16], ⟨135, true, (21601/50000)⟩⟩, ⟨.polynomial 53, [18, 70, 17], ⟨145, true, (4554/15625)⟩⟩, ⟨.polynomial 54, [18, 67, 42], ⟨156, true, (15943/50000)⟩⟩]
def state19 : List Endpoint := [⟨156, true, (15943/50000)⟩, ⟨145, true, (4554/15625)⟩, ⟨135, true, (21601/50000)⟩, ⟨256, true, (172259/500000)⟩, ⟨245, true, (26201/62500)⟩, ⟨234, true, (57847/200000)⟩, ⟨45, true, (286587/1000000)⟩, ⟨34, true, (74149/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 66, [36, 61], ⟨78, true, (160753/1000000)⟩⟩, ⟨.polynomial 55, [29, 42], ⟨127, true, (177679/1000000)⟩⟩, ⟨.polynomial 26, [27, 42], ⟨358, true, (196869/1000000)⟩⟩, ⟨.polynomial 27, [8], ⟨123, true, (57847/200000)⟩⟩, ⟨.polynomial 28, [5], ⟨134, false, (11071/15625)⟩⟩, ⟨.polynomial 67, [7], ⟨345, false, (28399/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,5, false⟩, [67, 86, 95, 17, 29, 60], ⟨256, false, (134799/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [68, 87, 96, 18, 13, 11, 80], ⟨456, true, (176987/1000000)⟩⟩]
def state20 : List Endpoint := [⟨456, true, (176987/1000000)⟩, ⟨256, false, (134799/250000)⟩, ⟨345, false, (28399/50000)⟩, ⟨134, false, (11071/15625)⟩, ⟨123, true, (57847/200000)⟩, ⟨358, true, (196869/1000000)⟩, ⟨127, true, (177679/1000000)⟩, ⟨78, true, (160753/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [68, 82, 97, 20, 102, 34, 50], ⟨467, true, (135493/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [69, 83, 98, 21, 43, 23, 22], ⟨167, true, (32537/250000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 2,4, true⟩, [3, 78, 20, 93, 66, 96], ⟨247, false, (435939/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 4,5, false⟩, [4, 79, 21, 94, 15, 3], ⟨457, true, (6427/62500)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 4,8, true⟩, [5, 80, 22, 95, 97, 85, 82], ⟨478, true, (125081/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,1, false⟩, [6, 81, 23, 96, 97, 13], ⟨157, true, (49163/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,8, true⟩, [7, 82, 24, 97, 96, 32], ⟨578, true, (2346/15625)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [69, 33, 95, 18, 113, 108, 39], ⟨16, true, (2393/25000)⟩⟩]
def state21 : List Endpoint := [⟨16, true, (2393/25000)⟩, ⟨578, true, (2346/15625)⟩, ⟨157, true, (49163/500000)⟩, ⟨478, true, (125081/1000000)⟩, ⟨457, true, (6427/62500)⟩, ⟨247, false, (435939/1000000)⟩, ⟨167, true, (32537/250000)⟩, ⟨467, true, (135493/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 2,8, true⟩, [70, 1, 52, 99, 70], ⟨278, false, (298093/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [71, 2, 53, 100, 76, 11, 94], ⟨347, false, (67033/125000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,5, true⟩, [72, 3, 54, 101, 76, 15], ⟨357, false, (79499/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,8, true⟩, [73, 4, 55, 102, 76, 70], ⟨378, false, (486373/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [2, 11, 95, 98, 25, 57], ⟨236, true, (52451/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,1, true⟩, [1, 56, 95, 96, 17, 19, 49], ⟨126, true, (249603/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,9, true⟩, [2, 57, 96, 97, 55, 31, 49], ⟨269, true, (25859/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [73, 9, 95, 11, 39, 54, 7], ⟨67, true, (146069/1000000)⟩⟩]
def state22 : List Endpoint := [⟨67, true, (146069/1000000)⟩, ⟨269, true, (25859/125000)⟩, ⟨126, true, (249603/1000000)⟩, ⟨236, true, (52451/500000)⟩, ⟨378, false, (486373/1000000)⟩, ⟨357, false, (79499/250000)⟩, ⟨347, false, (67033/125000)⟩, ⟨278, false, (298093/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨67, true, (146069/1000000)⟩, ⟨269, true, (25859/125000)⟩, ⟨126, true, (249603/1000000)⟩, ⟨236, true, (52451/500000)⟩, ⟨378, false, (486373/1000000)⟩, ⟨357, false, (79499/250000)⟩, ⟨347, false, (67033/125000)⟩, ⟨278, false, (298093/500000)⟩, ⟨578, true, (2346/15625)⟩, ⟨157, true, (49163/500000)⟩, ⟨478, true, (125081/1000000)⟩, ⟨457, true, (6427/62500)⟩, ⟨247, false, (435939/1000000)⟩, ⟨167, true, (32537/250000)⟩, ⟨467, true, (135493/1000000)⟩, ⟨456, true, (176987/1000000)⟩, ⟨256, false, (134799/250000)⟩, ⟨134, false, (11071/15625)⟩, ⟨123, true, (57847/200000)⟩, ⟨358, true, (196869/1000000)⟩, ⟨127, true, (177679/1000000)⟩, ⟨78, true, (160753/1000000)⟩, ⟨256, true, (172259/500000)⟩, ⟨234, true, (57847/200000)⟩, ⟨34, true, (74149/200000)⟩, ⟨28, true, (69867/200000)⟩, ⟨178, true, (81879/500000)⟩, ⟨568, true, (44127/250000)⟩, ⟨247, true, (225629/1000000)⟩, ⟨18, true, (24907/250000)⟩, ⟨128, true, (106593/250000)⟩, ⟨235, true, (250831/500000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨358, false, (31657/55000)⟩, ⟨129, false, (332981149811/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 27, 29, 31, 32, 37, 42, 45, 48, 52, 53, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [34, 9, 56, 11, 23, 31, 18], ⟨237, true, (161779/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [35, 10, 57, 12, 71, 23, 3], ⟨267, true, (161617/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [36, 11, 58, 13, 71, 68, 32], ⟨278, true, (372383/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [37, 12, 59, 14, 57, 30, 53], ⟨678, true, (26623/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [36, 51, 55, 12, 81, 33, 78], ⟨17, true, (9387/100000)⟩⟩, ⟨.polynomial 30, [23, 41], ⟨239, true, (203167/1000000)⟩⟩, ⟨.polynomial 32, [82, 6, 58], ⟨56, true, (332069/1000000)⟩⟩, ⟨.polynomial 33, [83, 28, 15], ⟨58, true, (403897/1000000)⟩⟩]
def state23 : List Endpoint := [⟨58, true, (403897/1000000)⟩, ⟨56, true, (332069/1000000)⟩, ⟨239, true, (203167/1000000)⟩, ⟨17, true, (9387/100000)⟩, ⟨678, true, (26623/250000)⟩, ⟨278, true, (372383/1000000)⟩, ⟨267, true, (161617/1000000)⟩, ⟨237, true, (161779/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 56, [11, 78, 70], ⟨234, true, (145451/500000)⟩⟩, ⟨.polynomial 34, [8, 76, 69], ⟨235, true, (254779/500000)⟩⟩, ⟨.polynomial 57, [38, 77, 21], ⟨245, true, (421461/1000000)⟩⟩, ⟨.polynomial 35, [78, 9, 63], ⟨256, true, (347617/1000000)⟩⟩, ⟨.polynomial 36, [14, 76, 62], ⟨128, true, (435603/1000000)⟩⟩, ⟨.polynomial 58, [77, 14, 61], ⟨289, true, (49109/125000)⟩⟩, ⟨.polynomial 37, [76, 73, 28], ⟨347, true, (321493/1000000)⟩⟩, ⟨.polynomial 38, [74, 73, 11], ⟨378, true, (73123/250000)⟩⟩]
def state24 : List Endpoint := [⟨378, true, (73123/250000)⟩, ⟨347, true, (321493/1000000)⟩, ⟨289, true, (49109/125000)⟩, ⟨128, true, (435603/1000000)⟩, ⟨256, true, (347617/1000000)⟩, ⟨245, true, (421461/1000000)⟩, ⟨235, true, (254779/500000)⟩, ⟨234, true, (145451/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 39, [25, 68, 29], ⟨156, true, (160737/500000)⟩⟩, ⟨.polynomial 59, [26, 25, 43], ⟨158, true, (103057/250000)⟩⟩, ⟨.polynomial 41, [100, 10, 43, 95, 64], ⟨18, true, (50761/500000)⟩⟩, ⟨.polynomial 42, [101, 85, 44, 87, 56], ⟨25, true, (11341/62500)⟩⟩, ⟨.polynomial 43, [0, 84, 45, 8, 58], ⟨26, true, (82393/500000)⟩⟩, ⟨.polynomial 44, [12, 80, 20, 83, 27], ⟨236, true, (333/3125)⟩⟩, ⟨.polynomial 5, [13, 78, 93, 7, 39], ⟨247, true, (57689/250000)⟩⟩, ⟨.polynomial 68, [13, 80, 12, 42, 61], ⟨345, true, (38829/250000)⟩⟩]
def state25 : List Endpoint := [⟨345, true, (38829/250000)⟩, ⟨247, true, (57689/250000)⟩, ⟨236, true, (333/3125)⟩, ⟨26, true, (82393/500000)⟩, ⟨25, true, (11341/62500)⟩, ⟨18, true, (50761/500000)⟩, ⟨158, true, (103057/250000)⟩, ⟨156, true, (160737/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 60, [13, 76, 91, 39, 40], ⟨457, true, (103219/1000000)⟩⟩, ⟨.polynomial 46, [93, 77, 92, 8, 41], ⟨157, true, (98777/1000000)⟩⟩, ⟨.polynomial 69, [13, 79, 91, 8, 65], ⟨189, true, (93941/1000000)⟩⟩, ⟨.polynomial 61, [19, 91, 100, 93, 72], ⟨568, true, (177393/1000000)⟩⟩, ⟨.polynomial 62, [97, 10, 15, 85, 66], ⟨148, true, (185293/1000000)⟩⟩, ⟨.polynomial 9, [18, 102, 86, 8, 98, 22, 67], ⟨46, true, (8767/50000)⟩⟩, ⟨.polynomial 47, [54, 97, 15, 10, 108, 20, 70], ⟨37, true, (40639/200000)⟩⟩, ⟨.polynomial 11, [94, 98, 87, 21, 16, 99, 71], ⟨137, true, (121467/500000)⟩⟩]
def state26 : List Endpoint := [⟨137, true, (121467/500000)⟩, ⟨37, true, (40639/200000)⟩, ⟨46, true, (8767/50000)⟩, ⟨148, true, (185293/1000000)⟩, ⟨568, true, (177393/1000000)⟩, ⟨189, true, (93941/1000000)⟩, ⟨157, true, (98777/1000000)⟩, ⟨457, true, (103219/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 12, [88, 98, 42, 100, 3, 99, 72], ⟨178, true, (164053/1000000)⟩⟩, ⟨.polynomial 48, [92, 58, 33, 105, 2, 97, 40], ⟨36, true, (4359/40000)⟩⟩, ⟨.polynomial 70, [105, 93, 90, 12, 54, 96, 46], ⟨136, true, (151179/1000000)⟩⟩, ⟨.polynomial 49, [99, 4, 108, 34, 60, 94, 39], ⟨26, true, (167517/1000000)⟩⟩, ⟨.polynomial 71, [25, 86, 93, 38, 105, 19, 74], ⟨146, true, (5663/31250)⟩⟩, ⟨.polynomial 63, [28, 50, 108, 96, 55, 51, 54], ⟨267, true, (3289/20000)⟩⟩, ⟨.polynomial 16, [106, 85, 25, 89, 104, 87, 71], ⟨279, true, (76499/500000)⟩⟩, ⟨.polynomial 17, [3, 112, 103], ⟨28, true, (353517/1000000)⟩⟩]
def state27 : List Endpoint := [⟨28, true, (353517/1000000)⟩, ⟨279, true, (76499/500000)⟩, ⟨267, true, (3289/20000)⟩, ⟨146, true, (5663/31250)⟩, ⟨26, true, (167517/1000000)⟩, ⟨136, true, (151179/1000000)⟩, ⟨36, true, (4359/40000)⟩, ⟨178, true, (164053/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨28, true, (353517/1000000)⟩, ⟨279, true, (76499/500000)⟩, ⟨267, true, (3289/20000)⟩, ⟨146, true, (5663/31250)⟩, ⟨26, true, (167517/1000000)⟩, ⟨136, true, (151179/1000000)⟩, ⟨36, true, (4359/40000)⟩, ⟨178, true, (164053/1000000)⟩, ⟨137, true, (121467/500000)⟩, ⟨46, true, (8767/50000)⟩, ⟨568, true, (177393/1000000)⟩, ⟨189, true, (93941/1000000)⟩, ⟨157, true, (98777/1000000)⟩, ⟨457, true, (103219/1000000)⟩, ⟨345, true, (38829/250000)⟩, ⟨247, true, (57689/250000)⟩, ⟨236, true, (333/3125)⟩, ⟨25, true, (11341/62500)⟩, ⟨18, true, (50761/500000)⟩, ⟨378, true, (73123/250000)⟩, ⟨347, true, (321493/1000000)⟩, ⟨289, true, (49109/125000)⟩, ⟨128, true, (435603/1000000)⟩, ⟨235, true, (254779/500000)⟩, ⟨56, true, (332069/1000000)⟩, ⟨239, true, (203167/1000000)⟩, ⟨17, true, (9387/100000)⟩, ⟨678, true, (26623/250000)⟩, ⟨278, true, (372383/1000000)⟩, ⟨237, true, (161779/500000)⟩, ⟨357, false, (79499/250000)⟩, ⟨278, false, (298093/500000)⟩, ⟨478, true, (125081/1000000)⟩, ⟨167, true, (32537/250000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨358, false, (31657/55000)⟩, ⟨129, false, (332981149811/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 20, 21, 24, 25, 26, 27, 30, 33, 34, 35, 36, 37, 39, 45, 47, 50, 53, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 18, [6, 9, 62], ⟨34, true, (75463/200000)⟩⟩, ⟨.polynomial 64, [78, 76, 14], ⟨45, true, (289219/1000000)⟩⟩, ⟨.polynomial 51, [18, 71, 64], ⟨234, true, (3657/12500)⟩⟩, ⟨.polynomial 21, [18, 69, 16], ⟨245, true, (17079/40000)⟩⟩, ⟨.polynomial 22, [70, 6, 56], ⟨256, true, (7009/20000)⟩⟩, ⟨.polynomial 72, [67, 10, 8], ⟨134, true, (85079/200000)⟩⟩, ⟨.polynomial 65, [66, 14, 18], ⟨135, true, (434711/1000000)⟩⟩, ⟨.polynomial 53, [20, 63, 19], ⟨145, true, (73749/250000)⟩⟩]
def state28 : List Endpoint := [⟨145, true, (73749/250000)⟩, ⟨135, true, (434711/1000000)⟩, ⟨134, true, (85079/200000)⟩, ⟨256, true, (7009/20000)⟩, ⟨245, true, (17079/40000)⟩, ⟨234, true, (3657/12500)⟩, ⟨45, true, (289219/1000000)⟩, ⟨34, true, (75463/200000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 54, [20, 60, 41], ⟨156, true, (12877/40000)⟩⟩, ⟨.polynomial 66, [37, 55], ⟨78, true, (32573/200000)⟩⟩, ⟨.polynomial 55, [32, 41], ⟨127, true, (181741/1000000)⟩⟩, ⟨.polynomial 26, [30, 41], ⟨358, true, (201571/1000000)⟩⟩, ⟨.polynomial 27, [9], ⟨123, true, (3657/12500)⟩⟩, ⟨.polynomial 28, [5], ⟨134, false, (176251/250000)⟩⟩, ⟨.polynomial 28, [8], ⟨145, false, (114921/200000)⟩⟩, ⟨.polynomial 67, [29], ⟨135, false, (211171/250000)⟩⟩]
def state29 : List Endpoint := [⟨135, false, (211171/250000)⟩, ⟨145, false, (114921/200000)⟩, ⟨134, false, (176251/250000)⟩, ⟨123, true, (3657/12500)⟩, ⟨358, true, (201571/1000000)⟩, ⟨127, true, (181741/1000000)⟩, ⟨78, true, (32573/200000)⟩, ⟨156, true, (12877/40000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 67, [9], ⟨345, false, (565289/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,5, false⟩, [63, 80, 89, 21, 34, 56], ⟨256, false, (538781/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [64, 81, 90, 22, 16, 14, 75], ⟨456, true, (89333/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [64, 77, 91, 25, 96, 39, 51], ⟨467, true, (16999/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [65, 78, 92, 26, 46, 28, 27], ⟨167, true, (65621/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 2,4, true⟩, [3, 73, 23, 87, 62, 90], ⟨247, false, (435743/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 4,5, false⟩, [4, 74, 24, 88, 18, 3], ⟨457, true, (5227/50000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 4,8, true⟩, [5, 75, 25, 89, 91, 80, 77], ⟨478, true, (25021/200000)⟩⟩]
def state30 : List Endpoint := [⟨478, true, (25021/200000)⟩, ⟨457, true, (5227/50000)⟩, ⟨247, false, (435743/1000000)⟩, ⟨167, true, (65621/500000)⟩, ⟨467, true, (16999/125000)⟩, ⟨456, true, (89333/500000)⟩, ⟨256, false, (538781/1000000)⟩, ⟨345, false, (565289/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,6,5), 7, 5,1, false⟩, [6, 76, 26, 90, 91, 15], ⟨157, true, (98931/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,8, true⟩, [7, 77, 27, 91, 90, 35], ⟨578, true, (37603/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,2, false⟩, [65, 36, 89, 21, 43, 26], ⟨26, true, (167711/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [66, 37, 90, 22, 108, 103, 45], ⟨16, true, (48279/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,8, true⟩, [67, 2, 56, 94, 67], ⟨278, false, (297959/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [68, 3, 57, 95, 73, 12, 90], ⟨347, false, (534541/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,5, true⟩, [69, 4, 58, 96, 73, 18], ⟨357, false, (62629/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,8, true⟩, [70, 5, 59, 97, 73, 67], ⟨378, false, (60791/125000)⟩⟩]
def state31 : List Endpoint := [⟨378, false, (60791/125000)⟩, ⟨357, false, (62629/200000)⟩, ⟨347, false, (534541/1000000)⟩, ⟨278, false, (297959/500000)⟩, ⟨16, true, (48279/500000)⟩, ⟨26, true, (167711/1000000)⟩, ⟨578, true, (37603/250000)⟩, ⟨157, true, (98931/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [71, 6, 60, 98, 96, 85, 43], ⟨179, true, (5819/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [3, 13, 92, 95, 30, 62], ⟨236, true, (13399/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,1, true⟩, [2, 61, 92, 93, 21, 23, 56], ⟨126, true, (31819/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,9, true⟩, [3, 62, 93, 94, 60, 36, 56], ⟨269, true, (104927/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [21, 11, 92, 13, 45, 60, 8], ⟨67, true, (148239/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [22, 12, 93, 14, 34, 60, 24], ⟨237, true, (327681/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [23, 13, 94, 15, 106, 103, 60], ⟨278, true, (374659/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [24, 14, 95, 16, 93, 49, 89], ⟨678, true, (106659/1000000)⟩⟩]
def state32 : List Endpoint := [⟨678, true, (106659/1000000)⟩, ⟨278, true, (374659/1000000)⟩, ⟨237, true, (327681/1000000)⟩, ⟨67, true, (148239/1000000)⟩, ⟨269, true, (104927/500000)⟩, ⟨126, true, (31819/125000)⟩, ⟨236, true, (13399/125000)⟩, ⟨179, true, (5819/62500)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨678, true, (106659/1000000)⟩, ⟨278, true, (374659/1000000)⟩, ⟨237, true, (327681/1000000)⟩, ⟨67, true, (148239/1000000)⟩, ⟨269, true, (104927/500000)⟩, ⟨126, true, (31819/125000)⟩, ⟨236, true, (13399/125000)⟩, ⟨179, true, (5819/62500)⟩, ⟨378, false, (60791/125000)⟩, ⟨357, false, (62629/200000)⟩, ⟨347, false, (534541/1000000)⟩, ⟨278, false, (297959/500000)⟩, ⟨26, true, (167711/1000000)⟩, ⟨578, true, (37603/250000)⟩, ⟨157, true, (98931/1000000)⟩, ⟨478, true, (25021/200000)⟩, ⟨457, true, (5227/50000)⟩, ⟨247, false, (435743/1000000)⟩, ⟨167, true, (65621/500000)⟩, ⟨467, true, (16999/125000)⟩, ⟨456, true, (89333/500000)⟩, ⟨256, false, (538781/1000000)⟩, ⟨135, false, (211171/250000)⟩, ⟨134, false, (176251/250000)⟩, ⟨123, true, (3657/12500)⟩, ⟨358, true, (201571/1000000)⟩, ⟨127, true, (181741/1000000)⟩, ⟨78, true, (32573/200000)⟩, ⟨134, true, (85079/200000)⟩, ⟨256, true, (7009/20000)⟩, ⟨34, true, (75463/200000)⟩, ⟨178, true, (164053/1000000)⟩, ⟨247, true, (57689/250000)⟩, ⟨18, true, (50761/500000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨358, false, (31657/55000)⟩, ⟨129, false, (332981149811/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 28, 29, 30, 34, 35, 39, 47, 55, 58, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [34, 48, 51, 13, 76, 33, 73], ⟨17, true, (94119/1000000)⟩⟩, ⟨.polynomial 30, [25, 38], ⟨239, true, (205503/1000000)⟩⟩, ⟨.polynomial 31, [14, 74, 65], ⟨28, true, (353711/1000000)⟩⟩, ⟨.polynomial 32, [78, 6, 55], ⟨56, true, (334239/1000000)⟩⟩, ⟨.polynomial 33, [79, 31, 17], ⟨58, true, (406277/1000000)⟩⟩, ⟨.polynomial 56, [11, 74, 67], ⟨234, true, (36649/125000)⟩⟩, ⟨.polynomial 34, [8, 72, 66], ⟨235, true, (513681/1000000)⟩⟩, ⟨.polynomial 57, [39, 73, 23], ⟨245, true, (53537/125000)⟩⟩]
def state33 : List Endpoint := [⟨245, true, (53537/125000)⟩, ⟨235, true, (513681/1000000)⟩, ⟨234, true, (36649/125000)⟩, ⟨58, true, (406277/1000000)⟩, ⟨56, true, (334239/1000000)⟩, ⟨28, true, (353711/1000000)⟩, ⟨239, true, (205503/1000000)⟩, ⟨17, true, (94119/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 36, [13, 71, 58], ⟨128, true, (55069/125000)⟩⟩, ⟨.polynomial 58, [72, 13, 58], ⟨289, true, (197927/500000)⟩⟩, ⟨.polynomial 37, [72, 69, 29], ⟨347, true, (40249/125000)⟩⟩, ⟨.polynomial 38, [70, 69, 11], ⟨378, true, (292659/1000000)⟩⟩, ⟨.polynomial 39, [26, 64, 30], ⟨156, true, (323173/1000000)⟩⟩, ⟨.polynomial 59, [27, 26, 44], ⟨158, true, (103349/250000)⟩⟩, ⟨.polynomial 41, [95, 9, 11, 90, 61], ⟨18, true, (102433/1000000)⟩⟩, ⟨.polynomial 42, [96, 80, 12, 82, 53], ⟨25, true, (36553/200000)⟩⟩]
def state34 : List Endpoint := [⟨25, true, (36553/200000)⟩, ⟨18, true, (102433/1000000)⟩, ⟨158, true, (103349/250000)⟩, ⟨156, true, (323173/1000000)⟩, ⟨378, true, (292659/1000000)⟩, ⟨347, true, (40249/125000)⟩, ⟨289, true, (197927/500000)⟩, ⟨128, true, (55069/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 43, [0, 79, 13, 45, 55], ⟨26, true, (167937/1000000)⟩⟩, ⟨.polynomial 44, [11, 76, 19, 79, 27], ⟨236, true, (5401/50000)⟩⟩, ⟨.polynomial 5, [12, 74, 88, 7, 41], ⟨247, true, (232517/1000000)⟩⟩, ⟨.polynomial 68, [12, 76, 11, 44, 58], ⟨345, true, (6391/40000)⟩⟩, ⟨.polynomial 60, [12, 72, 86, 40, 41], ⟨457, true, (1637/15625)⟩⟩, ⟨.polynomial 46, [88, 73, 87, 8, 42], ⟨157, true, (49573/500000)⟩⟩, ⟨.polynomial 69, [13, 75, 86, 8, 62], ⟨189, true, (94619/1000000)⟩⟩, ⟨.polynomial 73, [20, 80, 18, 91, 62], ⟨48, true, (174241/1000000)⟩⟩]
def state35 : List Endpoint := [⟨48, true, (174241/1000000)⟩, ⟨189, true, (94619/1000000)⟩, ⟨157, true, (49573/500000)⟩, ⟨457, true, (1637/15625)⟩, ⟨345, true, (6391/40000)⟩, ⟨247, true, (232517/1000000)⟩, ⟨236, true, (5401/50000)⟩, ⟨26, true, (167937/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 61, [19, 87, 96, 89, 70], ⟨568, true, (177777/1000000)⟩⟩, ⟨.polynomial 62, [93, 11, 16, 82, 64], ⟨148, true, (18623/100000)⟩⟩, ⟨.polynomial 9, [18, 98, 83, 9, 94, 22, 65], ⟨46, true, (11073/62500)⟩⟩, ⟨.polynomial 47, [57, 93, 16, 11, 104, 20, 68], ⟨37, true, (102689/500000)⟩⟩, ⟨.polynomial 11, [56, 94, 84, 21, 17, 95, 69], ⟨137, true, (243803/1000000)⟩⟩, ⟨.polynomial 12, [85, 94, 44, 96, 3, 95, 70], ⟨178, true, (41047/250000)⟩⟩, ⟨.polynomial 48, [89, 27, 33, 101, 2, 93, 41], ⟨36, true, (55193/500000)⟩⟩, ⟨.polynomial 70, [101, 90, 87, 13, 57, 93, 48], ⟨136, true, (76213/500000)⟩⟩]
def state36 : List Endpoint := [⟨136, true, (76213/500000)⟩, ⟨36, true, (55193/500000)⟩, ⟨178, true, (41047/250000)⟩, ⟨137, true, (243803/1000000)⟩, ⟨37, true, (102689/500000)⟩, ⟨46, true, (11073/62500)⟩, ⟨148, true, (18623/100000)⟩, ⟨568, true, (177777/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 49, [95, 4, 104, 34, 29, 91, 40], ⟨26, true, (21197/125000)⟩⟩, ⟨.polynomial 74, [112, 89, 109, 22, 111, 12, 55], ⟨47, true, (18743/200000)⟩⟩, ⟨.polynomial 71, [26, 84, 91, 39, 102, 21, 73], ⟨146, true, (91543/500000)⟩⟩, ⟨.polynomial 63, [29, 53, 105, 94, 59, 54, 58], ⟨267, true, (167/1000)⟩⟩, ⟨.polynomial 16, [103, 84, 27, 87, 101, 43, 71], ⟨279, true, (153633/1000000)⟩⟩, ⟨.polynomial 17, [4, 109, 100], ⟨28, true, (44447/125000)⟩⟩, ⟨.polynomial 18, [7, 11, 100], ⟨34, true, (190277/500000)⟩⟩, ⟨.polynomial 64, [5, 114, 18], ⟨45, true, (291483/1000000)⟩⟩]
def state37 : List Endpoint := [⟨45, true, (291483/1000000)⟩, ⟨34, true, (190277/500000)⟩, ⟨28, true, (44447/125000)⟩, ⟨279, true, (153633/1000000)⟩, ⟨267, true, (167/1000)⟩, ⟨146, true, (91543/500000)⟩, ⟨47, true, (18743/200000)⟩, ⟨26, true, (21197/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨45, true, (291483/1000000)⟩, ⟨34, true, (190277/500000)⟩, ⟨28, true, (44447/125000)⟩, ⟨279, true, (153633/1000000)⟩, ⟨267, true, (167/1000)⟩, ⟨146, true, (91543/500000)⟩, ⟨47, true, (18743/200000)⟩, ⟨26, true, (21197/125000)⟩, ⟨136, true, (76213/500000)⟩, ⟨36, true, (55193/500000)⟩, ⟨178, true, (41047/250000)⟩, ⟨137, true, (243803/1000000)⟩, ⟨46, true, (11073/62500)⟩, ⟨568, true, (177777/1000000)⟩, ⟨48, true, (174241/1000000)⟩, ⟨189, true, (94619/1000000)⟩, ⟨157, true, (49573/500000)⟩, ⟨457, true, (1637/15625)⟩, ⟨345, true, (6391/40000)⟩, ⟨247, true, (232517/1000000)⟩, ⟨236, true, (5401/50000)⟩, ⟨25, true, (36553/200000)⟩, ⟨18, true, (102433/1000000)⟩, ⟨378, true, (292659/1000000)⟩, ⟨347, true, (40249/125000)⟩, ⟨289, true, (197927/500000)⟩, ⟨128, true, (55069/125000)⟩, ⟨235, true, (513681/1000000)⟩, ⟨58, true, (406277/1000000)⟩, ⟨56, true, (334239/1000000)⟩, ⟨239, true, (205503/1000000)⟩, ⟨17, true, (94119/1000000)⟩, ⟨678, true, (106659/1000000)⟩, ⟨278, true, (374659/1000000)⟩, ⟨237, true, (327681/1000000)⟩, ⟨357, false, (62629/200000)⟩, ⟨278, false, (297959/500000)⟩, ⟨478, true, (25021/200000)⟩, ⟨167, true, (65621/500000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨358, false, (31657/55000)⟩, ⟨129, false, (332981149811/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 28, 29, 30, 31, 33, 35, 36, 38, 39, 40, 41, 42, 49, 51, 55, 58, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 51, [20, 74, 67], ⟨234, true, (14701/50000)⟩⟩, ⟨.polynomial 21, [20, 72, 18], ⟨245, true, (86057/200000)⟩⟩, ⟨.polynomial 22, [73, 6, 59], ⟨256, true, (353/1000)⟩⟩, ⟨.polynomial 72, [70, 11, 8], ⟨134, true, (13391/31250)⟩⟩, ⟨.polynomial 65, [69, 15, 20], ⟨135, true, (435949/1000000)⟩⟩, ⟨.polynomial 53, [22, 66, 21], ⟨145, true, (148457/500000)⟩⟩, ⟨.polynomial 54, [22, 63, 44], ⟨156, true, (80847/250000)⟩⟩, ⟨.polynomial 55, [33, 43], ⟨127, true, (183921/1000000)⟩⟩]
def state38 : List Endpoint := [⟨127, true, (183921/1000000)⟩, ⟨156, true, (80847/250000)⟩, ⟨145, true, (148457/500000)⟩, ⟨135, true, (435949/1000000)⟩, ⟨134, true, (13391/31250)⟩, ⟨256, true, (353/1000)⟩, ⟨245, true, (86057/200000)⟩, ⟨234, true, (14701/50000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 26, [31, 43], ⟨358, true, (101537/500000)⟩⟩, ⟨.polynomial 27, [8], ⟨123, true, (14701/50000)⟩⟩, ⟨.polynomial 28, [4], ⟨134, false, (351543/500000)⟩⟩, ⟨.polynomial 28, [7], ⟨145, false, (17859/31250)⟩⟩, ⟨.polynomial 67, [30], ⟨135, false, (33609/40000)⟩⟩, ⟨.polynomial 67, [8], ⟨345, false, (564051/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,5, false⟩, [65, 82, 91, 21, 35, 58], ⟨256, false, (538569/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [66, 83, 92, 22, 15, 13, 77], ⟨456, true, (179567/1000000)⟩⟩]
def state39 : List Endpoint := [⟨456, true, (179567/1000000)⟩, ⟨256, false, (538569/1000000)⟩, ⟨345, false, (564051/1000000)⟩, ⟨135, false, (33609/40000)⟩, ⟨145, false, (17859/31250)⟩, ⟨134, false, (351543/500000)⟩, ⟨123, true, (14701/50000)⟩, ⟨358, true, (101537/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [66, 79, 93, 25, 22, 40, 53], ⟨467, true, (136619/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [67, 80, 94, 26, 48, 28, 27], ⟨167, true, (65871/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 2,4, true⟩, [3, 75, 22, 89, 64, 92], ⟨247, false, (435643/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 4,5, false⟩, [4, 76, 23, 90, 17, 3], ⟨457, true, (105309/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 4,8, true⟩, [5, 77, 24, 91, 93, 82, 79], ⟨478, true, (62559/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,1, false⟩, [6, 78, 25, 92, 93, 14], ⟨157, true, (49611/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,8, true⟩, [7, 79, 26, 93, 92, 35], ⟨578, true, (75269/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,2, false⟩, [67, 36, 91, 20, 44, 25], ⟨26, true, (42449/250000)⟩⟩]
def state40 : List Endpoint := [⟨26, true, (42449/250000)⟩, ⟨578, true, (75269/500000)⟩, ⟨157, true, (49611/500000)⟩, ⟨478, true, (62559/500000)⟩, ⟨457, true, (105309/1000000)⟩, ⟨247, false, (435643/1000000)⟩, ⟨167, true, (65871/500000)⟩, ⟨467, true, (136619/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [68, 37, 92, 21, 109, 105, 46], ⟨16, true, (96967/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,8, true⟩, [69, 2, 58, 96, 69], ⟨278, false, (37237/62500)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [70, 3, 59, 97, 75, 12, 92], ⟨347, false, (133433/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,5, true⟩, [71, 4, 60, 98, 75, 18], ⟨357, false, (38867/125000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,8, true⟩, [72, 5, 61, 99, 75, 69], ⟨378, false, (243153/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [73, 6, 62, 100, 98, 87, 44], ⟨179, true, (93179/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [3, 13, 94, 97, 29, 64], ⟨236, true, (13541/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,1, true⟩, [2, 63, 94, 95, 21, 23, 57], ⟨126, true, (51429/200000)⟩⟩]
def state41 : List Endpoint := [⟨126, true, (51429/200000)⟩, ⟨236, true, (13541/125000)⟩, ⟨179, true, (93179/1000000)⟩, ⟨378, false, (243153/500000)⟩, ⟨357, false, (38867/125000)⟩, ⟨347, false, (133433/250000)⟩, ⟨278, false, (37237/62500)⟩, ⟨16, true, (96967/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 2,9, true⟩, [3, 64, 95, 96, 62, 35, 57], ⟨269, true, (211331/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [21, 11, 94, 13, 45, 62, 8], ⟨67, true, (149503/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [22, 12, 95, 14, 48, 62, 56], ⟨78, true, (32869/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [23, 13, 96, 15, 34, 62, 25], ⟨237, true, (164883/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [24, 14, 97, 16, 109, 106, 62], ⟨278, true, (376303/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [25, 15, 98, 17, 96, 50, 92], ⟨678, true, (26699/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [77, 91, 94, 15, 119, 60, 116], ⟨17, true, (94239/1000000)⟩⟩, ⟨.polynomial 30, [29, 81], ⟨239, true, (206529/1000000)⟩⟩]
def state42 : List Endpoint := [⟨239, true, (206529/1000000)⟩, ⟨17, true, (94239/1000000)⟩, ⟨678, true, (26699/250000)⟩, ⟨278, true, (376303/1000000)⟩, ⟨237, true, (164883/500000)⟩, ⟨78, true, (32869/200000)⟩, ⟨67, true, (149503/1000000)⟩, ⟨269, true, (211331/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨239, true, (206529/1000000)⟩, ⟨17, true, (94239/1000000)⟩, ⟨678, true, (26699/250000)⟩, ⟨278, true, (376303/1000000)⟩, ⟨237, true, (164883/500000)⟩, ⟨78, true, (32869/200000)⟩, ⟨67, true, (149503/1000000)⟩, ⟨269, true, (211331/1000000)⟩, ⟨126, true, (51429/200000)⟩, ⟨236, true, (13541/125000)⟩, ⟨179, true, (93179/1000000)⟩, ⟨378, false, (243153/500000)⟩, ⟨357, false, (38867/125000)⟩, ⟨347, false, (133433/250000)⟩, ⟨278, false, (37237/62500)⟩, ⟨26, true, (42449/250000)⟩, ⟨578, true, (75269/500000)⟩, ⟨157, true, (49611/500000)⟩, ⟨478, true, (62559/500000)⟩, ⟨457, true, (105309/1000000)⟩, ⟨247, false, (435643/1000000)⟩, ⟨167, true, (65871/500000)⟩, ⟨467, true, (136619/1000000)⟩, ⟨456, true, (179567/1000000)⟩, ⟨256, false, (538569/1000000)⟩, ⟨135, false, (33609/40000)⟩, ⟨134, false, (351543/500000)⟩, ⟨123, true, (14701/50000)⟩, ⟨358, true, (101537/500000)⟩, ⟨127, true, (183921/1000000)⟩, ⟨134, true, (13391/31250)⟩, ⟨256, true, (353/1000)⟩, ⟨34, true, (190277/500000)⟩, ⟨47, true, (18743/200000)⟩, ⟨178, true, (41047/250000)⟩, ⟨247, true, (232517/1000000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨358, false, (31657/55000)⟩, ⟨129, false, (332981149811/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 30, 31, 32, 36, 37, 41, 46, 50, 59, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 31, [15, 74, 65], ⟨28, true, (88949/250000)⟩⟩, ⟨.polynomial 32, [78, 7, 55], ⟨56, true, (335503/1000000)⟩⟩, ⟨.polynomial 33, [79, 7, 18], ⟨58, true, (407883/1000000)⟩⟩, ⟨.polynomial 56, [12, 74, 67], ⟨234, true, (36791/125000)⟩⟩, ⟨.polynomial 34, [8, 72, 66], ⟨235, true, (257883/500000)⟩⟩, ⟨.polynomial 57, [40, 73, 24], ⟨245, true, (215413/500000)⟩⟩, ⟨.polynomial 36, [14, 71, 58], ⟨128, true, (88629/200000)⟩⟩, ⟨.polynomial 58, [72, 14, 58], ⟨289, true, (397331/1000000)⟩⟩]
def state43 : List Endpoint := [⟨289, true, (397331/1000000)⟩, ⟨128, true, (88629/200000)⟩, ⟨245, true, (215413/500000)⟩, ⟨235, true, (257883/500000)⟩, ⟨234, true, (36791/125000)⟩, ⟨58, true, (407883/1000000)⟩, ⟨56, true, (335503/1000000)⟩, ⟨28, true, (88949/250000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 37, [72, 69, 30], ⟨347, true, (322619/1000000)⟩⟩, ⟨.polynomial 38, [70, 69, 11], ⟨378, true, (73199/250000)⟩⟩, ⟨.polynomial 39, [27, 64, 31], ⟨156, true, (80991/250000)⟩⟩, ⟨.polynomial 59, [28, 27, 45], ⟨158, true, (103487/250000)⟩⟩, ⟨.polynomial 41, [94, 9, 11, 90, 61], ⟨18, true, (10293/100000)⟩⟩, ⟨.polynomial 42, [95, 80, 12, 82, 53], ⟨25, true, (183389/1000000)⟩⟩, ⟨.polynomial 43, [0, 79, 13, 45, 55], ⟨26, true, (84979/500000)⟩⟩, ⟨.polynomial 44, [11, 76, 19, 79, 28], ⟨236, true, (21749/200000)⟩⟩]
def state44 : List Endpoint := [⟨236, true, (21749/200000)⟩, ⟨26, true, (84979/500000)⟩, ⟨25, true, (183389/1000000)⟩, ⟨18, true, (10293/100000)⟩, ⟨158, true, (103487/250000)⟩, ⟨156, true, (80991/250000)⟩, ⟨378, true, (73199/250000)⟩, ⟨347, true, (322619/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 5, [12, 74, 88, 7, 42], ⟨247, true, (233681/1000000)⟩⟩, ⟨.polynomial 68, [12, 76, 11, 45, 58], ⟨345, true, (32277/200000)⟩⟩, ⟨.polynomial 60, [12, 72, 86, 41, 42], ⟨457, true, (52701/500000)⟩⟩, ⟨.polynomial 46, [88, 73, 87, 8, 43], ⟨157, true, (49661/500000)⟩⟩, ⟨.polynomial 69, [13, 75, 86, 8, 62], ⟨189, true, (11871/125000)⟩⟩, ⟨.polynomial 73, [20, 80, 18, 91, 62], ⟨48, true, (87503/500000)⟩⟩, ⟨.polynomial 61, [19, 87, 96, 89, 70], ⟨568, true, (178037/1000000)⟩⟩, ⟨.polynomial 62, [93, 11, 16, 82, 64], ⟨148, true, (186701/1000000)⟩⟩]
def state45 : List Endpoint := [⟨148, true, (186701/1000000)⟩, ⟨568, true, (178037/1000000)⟩, ⟨48, true, (87503/500000)⟩, ⟨189, true, (11871/125000)⟩, ⟨157, true, (49661/500000)⟩, ⟨457, true, (52701/500000)⟩, ⟨345, true, (32277/200000)⟩, ⟨247, true, (233681/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 9, [18, 98, 83, 9, 94, 22, 65], ⟨46, true, (44523/250000)⟩⟩, ⟨.polynomial 47, [57, 93, 16, 11, 58, 20, 68], ⟨37, true, (12943/62500)⟩⟩, ⟨.polynomial 11, [56, 94, 84, 21, 17, 95, 69], ⟨137, true, (61183/250000)⟩⟩, ⟨.polynomial 12, [85, 94, 45, 96, 3, 95, 70], ⟨178, true, (5133/31250)⟩⟩, ⟨.polynomial 48, [89, 27, 34, 101, 2, 93, 42], ⟨36, true, (111199/1000000)⟩⟩, ⟨.polynomial 70, [101, 90, 87, 13, 58, 93, 49], ⟨136, true, (153081/1000000)⟩⟩, ⟨.polynomial 49, [95, 4, 104, 34, 29, 91, 41], ⟨26, true, (42677/250000)⟩⟩, ⟨.polynomial 74, [111, 89, 109, 22, 110, 12, 56], ⟨47, true, (94351/1000000)⟩⟩]
def state46 : List Endpoint := [⟨47, true, (94351/1000000)⟩, ⟨26, true, (42677/250000)⟩, ⟨136, true, (153081/1000000)⟩, ⟨36, true, (111199/1000000)⟩, ⟨178, true, (5133/31250)⟩, ⟨137, true, (61183/250000)⟩, ⟨37, true, (12943/62500)⟩, ⟨46, true, (44523/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 71, [26, 84, 91, 40, 102, 21, 73], ⟨146, true, (183917/1000000)⟩⟩, ⟨.polynomial 63, [29, 54, 105, 94, 60, 55, 59], ⟨267, true, (168421/1000000)⟩⟩, ⟨.polynomial 16, [103, 84, 27, 87, 101, 44, 71], ⟨279, true, (76991/500000)⟩⟩, ⟨.polynomial 17, [4, 109, 100], ⟨28, true, (89177/250000)⟩⟩, ⟨.polynomial 18, [7, 11, 100], ⟨34, true, (382291/1000000)⟩⟩, ⟨.polynomial 64, [5, 114, 18], ⟨45, true, (292753/1000000)⟩⟩, ⟨.polynomial 51, [22, 109, 102], ⟨234, true, (58949/200000)⟩⟩, ⟨.polynomial 21, [22, 107, 20], ⟨245, true, (432083/1000000)⟩⟩]
def state47 : List Endpoint := [⟨245, true, (432083/1000000)⟩, ⟨234, true, (58949/200000)⟩, ⟨45, true, (292753/1000000)⟩, ⟨34, true, (382291/1000000)⟩, ⟨28, true, (89177/250000)⟩, ⟨279, true, (76991/500000)⟩, ⟨267, true, (168421/1000000)⟩, ⟨146, true, (183917/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨245, true, (432083/1000000)⟩, ⟨234, true, (58949/200000)⟩, ⟨45, true, (292753/1000000)⟩, ⟨34, true, (382291/1000000)⟩, ⟨28, true, (89177/250000)⟩, ⟨279, true, (76991/500000)⟩, ⟨267, true, (168421/1000000)⟩, ⟨146, true, (183917/1000000)⟩, ⟨47, true, (94351/1000000)⟩, ⟨26, true, (42677/250000)⟩, ⟨136, true, (153081/1000000)⟩, ⟨36, true, (111199/1000000)⟩, ⟨178, true, (5133/31250)⟩, ⟨137, true, (61183/250000)⟩, ⟨46, true, (44523/250000)⟩, ⟨568, true, (178037/1000000)⟩, ⟨48, true, (87503/500000)⟩, ⟨189, true, (11871/125000)⟩, ⟨157, true, (49661/500000)⟩, ⟨457, true, (52701/500000)⟩, ⟨345, true, (32277/200000)⟩, ⟨247, true, (233681/1000000)⟩, ⟨25, true, (183389/1000000)⟩, ⟨18, true, (10293/100000)⟩, ⟨378, true, (73199/250000)⟩, ⟨347, true, (322619/1000000)⟩, ⟨289, true, (397331/1000000)⟩, ⟨128, true, (88629/200000)⟩, ⟨235, true, (257883/500000)⟩, ⟨58, true, (407883/1000000)⟩, ⟨56, true, (335503/1000000)⟩, ⟨239, true, (206529/1000000)⟩, ⟨17, true, (94239/1000000)⟩, ⟨678, true, (26699/250000)⟩, ⟨278, true, (376303/1000000)⟩, ⟨237, true, (164883/500000)⟩, ⟨357, false, (38867/125000)⟩, ⟨278, false, (37237/62500)⟩, ⟨478, true, (62559/500000)⟩, ⟨167, true, (65871/500000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨358, false, (31657/55000)⟩, ⟨129, false, (332981149811/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22, 23, 26, 27, 30, 31, 32, 33, 35, 37, 38, 40, 41, 42, 43, 44, 52, 54, 58, 61, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 22, [72, 6, 58], ⟨256, true, (354421/1000000)⟩⟩, ⟨.polynomial 72, [69, 11, 8], ⟨134, true, (214999/500000)⟩⟩, ⟨.polynomial 65, [68, 15, 20], ⟨135, true, (218527/500000)⟩⟩, ⟨.polynomial 53, [22, 65, 21], ⟨145, true, (74431/250000)⟩⟩, ⟨.polynomial 54, [22, 62, 43], ⟨156, true, (10127/31250)⟩⟩, ⟨.polynomial 55, [32, 42], ⟨127, true, (92529/500000)⟩⟩, ⟨.polynomial 26, [30, 42], ⟨358, true, (101901/500000)⟩⟩, ⟨.polynomial 27, [8], ⟨123, true, (58949/200000)⟩⟩]
def state48 : List Endpoint := [⟨123, true, (58949/200000)⟩, ⟨358, true, (101901/500000)⟩, ⟨127, true, (92529/500000)⟩, ⟨156, true, (10127/31250)⟩, ⟨145, true, (74431/250000)⟩, ⟨135, true, (218527/500000)⟩, ⟨134, true, (214999/500000)⟩, ⟨256, true, (354421/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 28, [4], ⟨134, false, (175569/250000)⟩⟩, ⟨.polynomial 28, [7], ⟨145, false, (285001/500000)⟩⟩, ⟨.polynomial 67, [30], ⟨135, false, (167723/200000)⟩⟩, ⟨.polynomial 67, [8], ⟨345, false, (281473/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,5, false⟩, [64, 81, 90, 21, 34, 57], ⟨256, false, (134617/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [65, 82, 91, 22, 15, 13, 76], ⟨456, true, (90031/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [65, 78, 92, 25, 22, 39, 52], ⟨467, true, (137177/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [66, 79, 93, 26, 47, 28, 27], ⟨167, true, (132081/1000000)⟩⟩]
def state49 : List Endpoint := [⟨167, true, (132081/1000000)⟩, ⟨467, true, (137177/1000000)⟩, ⟨456, true, (90031/500000)⟩, ⟨256, false, (134617/250000)⟩, ⟨345, false, (281473/500000)⟩, ⟨135, false, (167723/200000)⟩, ⟨145, false, (285001/500000)⟩, ⟨134, false, (175569/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,6,5), 7, 2,4, true⟩, [3, 74, 22, 88, 63, 91], ⟨247, false, (87119/200000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 4,5, false⟩, [4, 75, 23, 89, 17, 3], ⟨457, true, (26431/250000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 4,8, true⟩, [5, 76, 24, 90, 92, 81, 78], ⟨478, true, (31281/250000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,1, false⟩, [6, 77, 25, 91, 92, 14], ⟨157, true, (49679/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,8, true⟩, [7, 78, 26, 92, 91, 35], ⟨578, true, (150611/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,2, false⟩, [66, 36, 90, 20, 43, 25], ⟨26, true, (34189/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [67, 37, 91, 21, 108, 104, 45], ⟨16, true, (97193/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,8, true⟩, [68, 2, 57, 95, 68], ⟨278, false, (595719/1000000)⟩⟩]
def state50 : List Endpoint := [⟨278, false, (595719/1000000)⟩, ⟨16, true, (97193/1000000)⟩, ⟨26, true, (34189/200000)⟩, ⟨578, true, (150611/1000000)⟩, ⟨157, true, (49679/500000)⟩, ⟨478, true, (31281/250000)⟩, ⟨457, true, (26431/250000)⟩, ⟨247, false, (87119/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [69, 3, 58, 96, 74, 12, 91], ⟨347, false, (66631/125000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,5, true⟩, [70, 4, 59, 97, 74, 18], ⟨357, false, (309381/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,8, true⟩, [71, 5, 60, 98, 74, 68], ⟨378, false, (243147/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [72, 6, 61, 99, 97, 86, 44], ⟨179, true, (46609/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [3, 13, 93, 96, 29, 63], ⟨236, true, (108957/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,1, true⟩, [2, 62, 93, 94, 21, 23, 56], ⟨126, true, (258503/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,9, true⟩, [3, 63, 94, 95, 61, 35, 56], ⟨269, true, (10603/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [21, 11, 93, 13, 45, 61, 8], ⟨67, true, (4693/31250)⟩⟩]
def state51 : List Endpoint := [⟨67, true, (4693/31250)⟩, ⟨269, true, (10603/50000)⟩, ⟨126, true, (258503/1000000)⟩, ⟨236, true, (108957/1000000)⟩, ⟨179, true, (46609/500000)⟩, ⟨378, false, (243147/500000)⟩, ⟨357, false, (309381/1000000)⟩, ⟨347, false, (66631/125000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨67, true, (4693/31250)⟩, ⟨269, true, (10603/50000)⟩, ⟨126, true, (258503/1000000)⟩, ⟨236, true, (108957/1000000)⟩, ⟨179, true, (46609/500000)⟩, ⟨378, false, (243147/500000)⟩, ⟨357, false, (309381/1000000)⟩, ⟨347, false, (66631/125000)⟩, ⟨278, false, (595719/1000000)⟩, ⟨26, true, (34189/200000)⟩, ⟨578, true, (150611/1000000)⟩, ⟨157, true, (49679/500000)⟩, ⟨478, true, (31281/250000)⟩, ⟨457, true, (26431/250000)⟩, ⟨247, false, (87119/200000)⟩, ⟨167, true, (132081/1000000)⟩, ⟨467, true, (137177/1000000)⟩, ⟨456, true, (90031/500000)⟩, ⟨256, false, (134617/250000)⟩, ⟨135, false, (167723/200000)⟩, ⟨145, false, (285001/500000)⟩, ⟨134, false, (175569/250000)⟩, ⟨123, true, (58949/200000)⟩, ⟨358, true, (101901/500000)⟩, ⟨127, true, (92529/500000)⟩, ⟨134, true, (214999/500000)⟩, ⟨256, true, (354421/1000000)⟩, ⟨234, true, (58949/200000)⟩, ⟨34, true, (382291/1000000)⟩, ⟨47, true, (94351/1000000)⟩, ⟨178, true, (5133/31250)⟩, ⟨568, true, (178037/1000000)⟩, ⟨48, true, (87503/500000)⟩, ⟨247, true, (233681/1000000)⟩, ⟨18, true, (10293/100000)⟩, ⟨128, true, (88629/200000)⟩, ⟨235, true, (257883/500000)⟩, ⟨58, true, (407883/1000000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨358, false, (31657/55000)⟩, ⟨129, false, (332981149811/605000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 30, 31, 33, 35, 40, 44, 47, 48, 53, 55, 59, 60, 61, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [20, 11, 60, 13, 32, 37, 34], ⟨78, true, (165249/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [21, 12, 61, 14, 28, 37, 23], ⟨237, true, (165403/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [22, 13, 62, 15, 74, 71, 37], ⟨278, true, (75431/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [23, 14, 63, 16, 61, 34, 57], ⟨678, true, (53437/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [42, 56, 59, 14, 84, 38, 81], ⟨17, true, (2947/31250)⟩⟩, ⟨.polynomial 30, [27, 46], ⟨239, true, (103519/500000)⟩⟩, ⟨.polynomial 31, [15, 82, 73], ⟨28, true, (71389/200000)⟩⟩, ⟨.polynomial 32, [86, 7, 63], ⟨56, true, (21011/62500)⟩⟩]
def state52 : List Endpoint := [⟨56, true, (21011/62500)⟩, ⟨28, true, (71389/200000)⟩, ⟨239, true, (103519/500000)⟩, ⟨17, true, (2947/31250)⟩, ⟨678, true, (53437/500000)⟩, ⟨278, true, (75431/200000)⟩, ⟨237, true, (165403/500000)⟩, ⟨78, true, (165249/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 33, [87, 7, 18], ⟨58, true, (20443/50000)⟩⟩, ⟨.polynomial 56, [12, 82, 75], ⟨234, true, (294957/1000000)⟩⟩, ⟨.polynomial 34, [8, 80, 74], ⟨235, true, (258403/500000)⟩⟩, ⟨.polynomial 57, [44, 81, 24], ⟨245, true, (86481/200000)⟩⟩, ⟨.polynomial 36, [14, 79, 66], ⟨128, true, (444503/1000000)⟩⟩, ⟨.polynomial 58, [80, 14, 66], ⟨289, true, (19903/50000)⟩⟩, ⟨.polynomial 37, [80, 77, 30], ⟨347, true, (323177/1000000)⟩⟩, ⟨.polynomial 38, [78, 77, 11], ⟨378, true, (146437/500000)⟩⟩]
def state53 : List Endpoint := [⟨378, true, (146437/500000)⟩, ⟨347, true, (323177/1000000)⟩, ⟨289, true, (19903/50000)⟩, ⟨128, true, (444503/1000000)⟩, ⟨245, true, (86481/200000)⟩, ⟨235, true, (258403/500000)⟩, ⟨234, true, (294957/1000000)⟩, ⟨58, true, (20443/50000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 39, [27, 72, 31], ⟨156, true, (324439/1000000)⟩⟩, ⟨.polynomial 59, [28, 27, 47], ⟨158, true, (16569/40000)⟩⟩, ⟨.polynomial 41, [102, 9, 11, 98, 69], ⟨18, true, (103217/1000000)⟩⟩, ⟨.polynomial 42, [103, 88, 12, 90, 61], ⟨25, true, (183733/1000000)⟩⟩, ⟨.polynomial 43, [0, 87, 13, 46, 63], ⟨26, true, (42771/250000)⟩⟩, ⟨.polynomial 44, [11, 84, 19, 87, 28], ⟨236, true, (4367/40000)⟩⟩, ⟨.polynomial 5, [12, 82, 96, 7, 43], ⟨247, true, (234371/1000000)⟩⟩, ⟨.polynomial 68, [12, 84, 11, 46, 66], ⟨345, true, (81129/500000)⟩⟩]
def state54 : List Endpoint := [⟨345, true, (81129/500000)⟩, ⟨247, true, (234371/1000000)⟩, ⟨236, true, (4367/40000)⟩, ⟨26, true, (42771/250000)⟩, ⟨25, true, (183733/1000000)⟩, ⟨18, true, (103217/1000000)⟩, ⟨158, true, (16569/40000)⟩, ⟨156, true, (324439/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 60, [12, 80, 94, 41, 42], ⟨457, true, (5289/50000)⟩⟩, ⟨.polynomial 46, [96, 81, 95, 8, 43], ⟨157, true, (99423/1000000)⟩⟩, ⟨.polynomial 73, [19, 87, 17, 98, 69], ⟨48, true, (87729/500000)⟩⟩, ⟨.polynomial 61, [18, 94, 103, 96, 77], ⟨568, true, (35639/200000)⟩⟩, ⟨.polynomial 62, [100, 10, 15, 89, 71], ⟨148, true, (186943/1000000)⟩⟩, ⟨.polynomial 9, [17, 105, 90, 8, 101, 21, 72], ⟨46, true, (35723/200000)⟩⟩, ⟨.polynomial 47, [58, 100, 15, 10, 59, 19, 75], ⟨37, true, (833/4000)⟩⟩, ⟨.polynomial 11, [56, 101, 91, 20, 16, 102, 76], ⟨137, true, (61319/250000)⟩⟩]
def state55 : List Endpoint := [⟨137, true, (61319/250000)⟩, ⟨37, true, (833/4000)⟩, ⟨46, true, (35723/200000)⟩, ⟨148, true, (186943/1000000)⟩, ⟨568, true, (35639/200000)⟩, ⟨48, true, (87729/500000)⟩, ⟨157, true, (99423/1000000)⟩, ⟨457, true, (5289/50000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 12, [92, 101, 44, 103, 3, 102, 77], ⟨178, true, (164291/1000000)⟩⟩, ⟨.polynomial 48, [96, 26, 33, 108, 2, 100, 41], ⟨36, true, (111679/1000000)⟩⟩, ⟨.polynomial 70, [108, 97, 94, 12, 58, 100, 48], ⟨136, true, (19179/125000)⟩⟩, ⟨.polynomial 49, [102, 4, 111, 33, 28, 98, 40], ⟨26, true, (171353/1000000)⟩⟩, ⟨.polynomial 74, [118, 96, 116, 21, 117, 11, 55], ⟨47, true, (23659/250000)⟩⟩, ⟨.polynomial 71, [25, 91, 98, 39, 109, 20, 80], ⟨146, true, (461/2500)⟩⟩, ⟨.polynomial 63, [28, 53, 112, 101, 60, 54, 59], ⟨267, true, (169251/1000000)⟩⟩, ⟨.polynomial 16, [110, 91, 26, 94, 108, 43, 78], ⟨279, true, (30833/200000)⟩⟩]
def state56 : List Endpoint := [⟨279, true, (30833/200000)⟩, ⟨267, true, (169251/1000000)⟩, ⟨146, true, (461/2500)⟩, ⟨47, true, (23659/250000)⟩, ⟨26, true, (171353/1000000)⟩, ⟨136, true, (19179/125000)⟩, ⟨36, true, (111679/1000000)⟩, ⟨178, true, (164291/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨279, true, (30833/200000)⟩, ⟨267, true, (169251/1000000)⟩, ⟨146, true, (461/2500)⟩, ⟨47, true, (23659/250000)⟩, ⟨26, true, (171353/1000000)⟩, ⟨136, true, (19179/125000)⟩, ⟨36, true, (111679/1000000)⟩, ⟨178, true, (164291/1000000)⟩, ⟨137, true, (61319/250000)⟩, ⟨46, true, (35723/200000)⟩, ⟨568, true, (35639/200000)⟩, ⟨48, true, (87729/500000)⟩, ⟨157, true, (99423/1000000)⟩, ⟨457, true, (5289/50000)⟩, ⟨345, true, (81129/500000)⟩, ⟨247, true, (234371/1000000)⟩, ⟨236, true, (4367/40000)⟩, ⟨25, true, (183733/1000000)⟩, ⟨18, true, (103217/1000000)⟩, ⟨378, true, (146437/500000)⟩, ⟨347, true, (323177/1000000)⟩, ⟨289, true, (19903/50000)⟩, ⟨128, true, (444503/1000000)⟩, ⟨235, true, (258403/500000)⟩, ⟨58, true, (20443/50000)⟩, ⟨56, true, (21011/62500)⟩, ⟨239, true, (103519/500000)⟩, ⟨17, true, (2947/31250)⟩, ⟨678, true, (53437/500000)⟩, ⟨278, true, (75431/200000)⟩, ⟨237, true, (165403/500000)⟩, ⟨357, false, (309381/1000000)⟩, ⟨278, false, (595719/1000000)⟩, ⟨478, true, (31281/250000)⟩, ⟨167, true, (132081/1000000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨358, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 20, 21, 24, 25, 26, 27, 29, 31, 32, 34, 35, 36, 37, 38, 46, 48, 52, 55, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 17, [4, 72, 63], ⟨28, true, (357353/1000000)⟩⟩, ⟨.polynomial 18, [7, 10, 63], ⟨34, true, (191647/500000)⟩⟩, ⟨.polynomial 64, [5, 77, 15], ⟨45, true, (36677/125000)⟩⟩, ⟨.polynomial 51, [19, 72, 65], ⟨234, true, (11807/40000)⟩⟩, ⟨.polynomial 21, [19, 70, 17], ⟨245, true, (433151/1000000)⟩⟩, ⟨.polynomial 22, [71, 6, 57], ⟨256, true, (355251/1000000)⟩⟩, ⟨.polynomial 72, [68, 11, 8], ⟨134, true, (26927/62500)⟩⟩, ⟨.polynomial 65, [67, 15, 19], ⟨135, true, (437699/1000000)⟩⟩]
def state57 : List Endpoint := [⟨135, true, (437699/1000000)⟩, ⟨134, true, (26927/62500)⟩, ⟨256, true, (355251/1000000)⟩, ⟨245, true, (433151/1000000)⟩, ⟨234, true, (11807/40000)⟩, ⟨45, true, (36677/125000)⟩, ⟨34, true, (191647/500000)⟩, ⟨28, true, (357353/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 53, [21, 64, 20], ⟨145, true, (298203/1000000)⟩⟩, ⟨.polynomial 54, [21, 61, 43], ⟨156, true, (40563/125000)⟩⟩, ⟨.polynomial 55, [32, 42], ⟨127, true, (185657/1000000)⟩⟩, ⟨.polynomial 26, [30, 42], ⟨358, true, (204301/1000000)⟩⟩, ⟨.polynomial 27, [8], ⟨123, true, (11807/40000)⟩⟩, ⟨.polynomial 28, [4], ⟨134, false, (701797/1000000)⟩⟩, ⟨.polynomial 28, [7], ⟨145, false, (35573/62500)⟩⟩, ⟨.polynomial 67, [29], ⟨135, false, (418871/500000)⟩⟩]
def state58 : List Endpoint := [⟨135, false, (418871/500000)⟩, ⟨145, false, (35573/62500)⟩, ⟨134, false, (701797/1000000)⟩, ⟨123, true, (11807/40000)⟩, ⟨358, true, (204301/1000000)⟩, ⟨127, true, (185657/1000000)⟩, ⟨156, true, (40563/125000)⟩, ⟨145, true, (298203/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 67, [8], ⟨345, false, (562301/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,5, false⟩, [63, 80, 89, 21, 34, 56], ⟨256, false, (538413/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [64, 81, 90, 22, 15, 13, 75], ⟨456, true, (90171/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [64, 77, 91, 25, 22, 39, 52], ⟨467, true, (68739/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [65, 78, 92, 26, 47, 28, 27], ⟨167, true, (33069/250000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 2,4, true⟩, [3, 73, 22, 87, 62, 90], ⟨247, false, (435569/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 4,5, false⟩, [4, 74, 23, 88, 17, 3], ⟨457, true, (6623/62500)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 4,8, true⟩, [5, 75, 24, 89, 91, 80, 77], ⟨478, true, (125127/1000000)⟩⟩]
def state59 : List Endpoint := [⟨478, true, (125127/1000000)⟩, ⟨457, true, (6623/62500)⟩, ⟨247, false, (435569/1000000)⟩, ⟨167, true, (33069/250000)⟩, ⟨467, true, (68739/500000)⟩, ⟨456, true, (90171/500000)⟩, ⟨256, false, (538413/1000000)⟩, ⟨345, false, (562301/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,6,5), 7, 5,1, false⟩, [6, 76, 25, 90, 91, 14], ⟨157, true, (24861/250000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,8, true⟩, [7, 77, 26, 91, 90, 35], ⟨578, true, (75327/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,2, false⟩, [65, 36, 89, 20, 43, 25], ⟨26, true, (171609/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [66, 37, 90, 21, 107, 103, 45], ⟨16, true, (24331/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,8, true⟩, [67, 2, 57, 94, 67], ⟨278, false, (148919/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [68, 3, 58, 95, 73, 12, 90], ⟨347, false, (26633/50000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,5, true⟩, [69, 4, 59, 96, 73, 18], ⟨357, false, (308561/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,8, true⟩, [70, 5, 60, 97, 73, 68], ⟨378, false, (486287/1000000)⟩⟩]
def state60 : List Endpoint := [⟨378, false, (486287/1000000)⟩, ⟨357, false, (308561/1000000)⟩, ⟨347, false, (26633/50000)⟩, ⟨278, false, (148919/250000)⟩, ⟨16, true, (24331/250000)⟩, ⟨26, true, (171609/1000000)⟩, ⟨578, true, (75327/500000)⟩, ⟨157, true, (24861/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [2, 12, 91, 94, 28, 62], ⟨236, true, (109293/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,1, true⟩, [1, 61, 91, 92, 20, 22, 55], ⟨126, true, (259229/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,9, true⟩, [2, 62, 92, 93, 60, 34, 55], ⟨269, true, (53107/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [20, 10, 91, 12, 44, 60, 7], ⟨67, true, (75277/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [21, 11, 92, 13, 47, 60, 54], ⟨78, true, (165779/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [22, 12, 93, 14, 33, 60, 24], ⟨237, true, (82847/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [23, 13, 94, 15, 106, 103, 60], ⟨278, true, (188811/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [24, 14, 95, 16, 93, 49, 89], ⟨678, true, (2673/25000)⟩⟩]
def state61 : List Endpoint := [⟨678, true, (2673/25000)⟩, ⟨278, true, (188811/500000)⟩, ⟨237, true, (82847/250000)⟩, ⟨78, true, (165779/1000000)⟩, ⟨67, true, (75277/500000)⟩, ⟨269, true, (53107/250000)⟩, ⟨126, true, (259229/1000000)⟩, ⟨236, true, (109293/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨678, true, (2673/25000)⟩, ⟨278, true, (188811/500000)⟩, ⟨237, true, (82847/250000)⟩, ⟨78, true, (165779/1000000)⟩, ⟨67, true, (75277/500000)⟩, ⟨269, true, (53107/250000)⟩, ⟨126, true, (259229/1000000)⟩, ⟨236, true, (109293/1000000)⟩, ⟨357, false, (308561/1000000)⟩, ⟨347, false, (26633/50000)⟩, ⟨278, false, (148919/250000)⟩, ⟨26, true, (171609/1000000)⟩, ⟨578, true, (75327/500000)⟩, ⟨157, true, (24861/250000)⟩, ⟨478, true, (125127/1000000)⟩, ⟨457, true, (6623/62500)⟩, ⟨247, false, (435569/1000000)⟩, ⟨167, true, (33069/250000)⟩, ⟨467, true, (68739/500000)⟩, ⟨456, true, (90171/500000)⟩, ⟨256, false, (538413/1000000)⟩, ⟨135, false, (418871/500000)⟩, ⟨134, false, (701797/1000000)⟩, ⟨123, true, (11807/40000)⟩, ⟨358, true, (204301/1000000)⟩, ⟨127, true, (185657/1000000)⟩, ⟨134, true, (26927/62500)⟩, ⟨256, true, (355251/1000000)⟩, ⟨34, true, (191647/500000)⟩, ⟨47, true, (23659/250000)⟩, ⟨178, true, (164291/1000000)⟩, ⟨247, true, (234371/1000000)⟩, ⟨18, true, (103217/1000000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨358, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 28, 29, 33, 34, 38, 43, 47, 55, 58, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [33, 45, 48, 12, 73, 32, 70], ⟨17, true, (47171/500000)⟩⟩, ⟨.polynomial 31, [12, 70, 61], ⟨28, true, (357609/1000000)⟩⟩, ⟨.polynomial 32, [74, 6, 51], ⟨56, true, (168277/500000)⟩⟩, ⟨.polynomial 33, [75, 6, 15], ⟨58, true, (409433/1000000)⟩⟩, ⟨.polynomial 56, [11, 70, 63], ⟨234, true, (295293/1000000)⟩⟩, ⟨.polynomial 34, [7, 68, 62], ⟨235, true, (129347/250000)⟩⟩, ⟨.polynomial 57, [37, 69, 21], ⟨245, true, (433339/1000000)⟩⟩, ⟨.polynomial 36, [13, 67, 54], ⟨128, true, (445229/1000000)⟩⟩]
def state62 : List Endpoint := [⟨128, true, (445229/1000000)⟩, ⟨245, true, (433339/1000000)⟩, ⟨235, true, (129347/250000)⟩, ⟨234, true, (295293/1000000)⟩, ⟨58, true, (409433/1000000)⟩, ⟨56, true, (168277/500000)⟩, ⟨28, true, (357609/1000000)⟩, ⟨17, true, (47171/500000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 58, [68, 13, 54], ⟨289, true, (99607/250000)⟩⟩, ⟨.polynomial 37, [68, 65, 27], ⟨347, true, (161739/500000)⟩⟩, ⟨.polynomial 38, [66, 65, 10], ⟨378, true, (7323/25000)⟩⟩, ⟨.polynomial 39, [24, 60, 28], ⟨156, true, (4059/12500)⟩⟩, ⟨.polynomial 59, [25, 24, 42], ⟨158, true, (414389/1000000)⟩⟩, ⟨.polynomial 41, [90, 9, 11, 86, 57], ⟨18, true, (103383/1000000)⟩⟩, ⟨.polynomial 42, [91, 76, 12, 78, 50], ⟨25, true, (45983/250000)⟩⟩, ⟨.polynomial 43, [0, 75, 13, 42, 52], ⟨26, true, (8587/50000)⟩⟩]
def state63 : List Endpoint := [⟨26, true, (8587/50000)⟩, ⟨25, true, (45983/250000)⟩, ⟨18, true, (103383/1000000)⟩, ⟨158, true, (414389/1000000)⟩, ⟨156, true, (4059/12500)⟩, ⟨378, true, (7323/25000)⟩, ⟨347, true, (161739/500000)⟩, ⟨289, true, (99607/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 44, [11, 72, 18, 75, 25], ⟨236, true, (21883/200000)⟩⟩, ⟨.polynomial 5, [12, 70, 84, 7, 39], ⟨247, true, (234757/1000000)⟩⟩, ⟨.polynomial 68, [12, 72, 11, 42, 55], ⟨345, true, (81403/500000)⟩⟩, ⟨.polynomial 60, [12, 68, 82, 38, 39], ⟨457, true, (106001/1000000)⟩⟩, ⟨.polynomial 46, [84, 69, 83, 8, 40], ⟨157, true, (99481/1000000)⟩⟩, ⟨.polynomial 69, [13, 71, 82, 8, 59], ⟨189, true, (5953/62500)⟩⟩, ⟨.polynomial 73, [20, 76, 18, 87, 59], ⟨48, true, (87861/500000)⟩⟩, ⟨.polynomial 61, [19, 83, 92, 85, 66], ⟨568, true, (178287/1000000)⟩⟩]
def state64 : List Endpoint := [⟨568, true, (178287/1000000)⟩, ⟨48, true, (87861/500000)⟩, ⟨189, true, (5953/62500)⟩, ⟨157, true, (99481/1000000)⟩, ⟨457, true, (106001/1000000)⟩, ⟨345, true, (81403/500000)⟩, ⟨247, true, (234757/1000000)⟩, ⟨236, true, (21883/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 62, [89, 11, 16, 78, 61], ⟨148, true, (93539/500000)⟩⟩, ⟨.polynomial 9, [18, 94, 79, 9, 90, 22, 62], ⟨46, true, (178917/1000000)⟩⟩, ⟨.polynomial 47, [54, 89, 16, 11, 55, 20, 65], ⟨37, true, (208851/1000000)⟩⟩, ⟨.polynomial 11, [53, 90, 80, 21, 17, 91, 66], ⟨137, true, (245577/1000000)⟩⟩, ⟨.polynomial 12, [81, 90, 42, 92, 3, 91, 67], ⟨178, true, (16431/100000)⟩⟩, ⟨.polynomial 48, [85, 27, 33, 97, 2, 89, 39], ⟨36, true, (111943/1000000)⟩⟩, ⟨.polynomial 70, [97, 86, 83, 13, 55, 89, 46], ⟨136, true, (153621/1000000)⟩⟩, ⟨.polynomial 74, [106, 84, 104, 21, 105, 11, 52], ⟨47, true, (94793/1000000)⟩⟩]
def state65 : List Endpoint := [⟨47, true, (94793/1000000)⟩, ⟨136, true, (153621/1000000)⟩, ⟨36, true, (111943/1000000)⟩, ⟨178, true, (16431/100000)⟩, ⟨137, true, (245577/1000000)⟩, ⟨37, true, (208851/1000000)⟩, ⟨46, true, (178917/1000000)⟩, ⟨148, true, (93539/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 71, [25, 79, 86, 38, 97, 20, 69], ⟨146, true, (184677/1000000)⟩⟩, ⟨.polynomial 63, [28, 50, 100, 89, 56, 51, 55], ⟨267, true, (169723/1000000)⟩⟩, ⟨.polynomial 17, [18, 103, 94], ⟨28, true, (17887/50000)⟩⟩, ⟨.polynomial 18, [5, 9, 94], ⟨34, true, (19193/50000)⟩⟩, ⟨.polynomial 64, [4, 108, 16], ⟨45, true, (146897/500000)⟩⟩, ⟨.polynomial 51, [20, 103, 96], ⟨234, true, (59083/200000)⟩⟩, ⟨.polynomial 21, [20, 101, 18], ⟨245, true, (216879/500000)⟩⟩, ⟨.polynomial 22, [102, 5, 88], ⟨256, true, (355723/1000000)⟩⟩]
def state66 : List Endpoint := [⟨256, true, (355723/1000000)⟩, ⟨245, true, (216879/500000)⟩, ⟨234, true, (59083/200000)⟩, ⟨45, true, (146897/500000)⟩, ⟨34, true, (19193/50000)⟩, ⟨28, true, (17887/50000)⟩, ⟨267, true, (169723/1000000)⟩, ⟨146, true, (184677/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨256, true, (355723/1000000)⟩, ⟨245, true, (216879/500000)⟩, ⟨234, true, (59083/200000)⟩, ⟨45, true, (146897/500000)⟩, ⟨34, true, (19193/50000)⟩, ⟨28, true, (17887/50000)⟩, ⟨267, true, (169723/1000000)⟩, ⟨146, true, (184677/1000000)⟩, ⟨47, true, (94793/1000000)⟩, ⟨136, true, (153621/1000000)⟩, ⟨36, true, (111943/1000000)⟩, ⟨178, true, (16431/100000)⟩, ⟨137, true, (245577/1000000)⟩, ⟨46, true, (178917/1000000)⟩, ⟨568, true, (178287/1000000)⟩, ⟨48, true, (87861/500000)⟩, ⟨189, true, (5953/62500)⟩, ⟨157, true, (99481/1000000)⟩, ⟨457, true, (106001/1000000)⟩, ⟨345, true, (81403/500000)⟩, ⟨247, true, (234757/1000000)⟩, ⟨26, true, (8587/50000)⟩, ⟨25, true, (45983/250000)⟩, ⟨18, true, (103383/1000000)⟩, ⟨378, true, (7323/25000)⟩, ⟨347, true, (161739/500000)⟩, ⟨289, true, (99607/250000)⟩, ⟨128, true, (445229/1000000)⟩, ⟨235, true, (129347/250000)⟩, ⟨58, true, (409433/1000000)⟩, ⟨56, true, (168277/500000)⟩, ⟨17, true, (47171/500000)⟩, ⟨678, true, (2673/25000)⟩, ⟨278, true, (188811/500000)⟩, ⟨237, true, (82847/250000)⟩, ⟨357, false, (308561/1000000)⟩, ⟨278, false, (148919/250000)⟩, ⟨478, true, (125127/1000000)⟩, ⟨167, true, (33069/250000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨358, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 29, 30, 31, 32, 34, 36, 37, 39, 40, 41, 42, 48, 50, 54, 57, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 72, [63, 9, 7], ⟨134, true, (215649/500000)⟩⟩, ⟨.polynomial 65, [62, 13, 18], ⟨135, true, (219029/500000)⟩⟩, ⟨.polynomial 53, [20, 59, 19], ⟨145, true, (149241/500000)⟩⟩, ⟨.polynomial 54, [20, 56, 41], ⟨156, true, (324757/1000000)⟩⟩, ⟨.polynomial 75, [30, 52], ⟨89, true, (10891/62500)⟩⟩, ⟨.polynomial 55, [32, 41], ⟨127, true, (185979/1000000)⟩⟩, ⟨.polynomial 26, [30, 41], ⟨358, true, (25571/125000)⟩⟩, ⟨.polynomial 27, [9], ⟨123, true, (59083/200000)⟩⟩]
def state67 : List Endpoint := [⟨123, true, (59083/200000)⟩, ⟨358, true, (25571/125000)⟩, ⟨127, true, (185979/1000000)⟩, ⟨89, true, (10891/62500)⟩, ⟨156, true, (324757/1000000)⟩, ⟨145, true, (149241/500000)⟩, ⟨135, true, (219029/500000)⟩, ⟨134, true, (215649/500000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 28, [5], ⟨134, false, (350759/500000)⟩⟩, ⟨.polynomial 28, [8], ⟨145, false, (284351/500000)⟩⟩, ⟨.polynomial 67, [29], ⟨135, false, (418597/500000)⟩⟩, ⟨.polynomial 67, [9], ⟨345, false, (280971/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,5, false⟩, [60, 76, 85, 33, 34, 55], ⟨256, false, (538381/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [61, 77, 86, 34, 16, 14, 71], ⟨456, true, (180501/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [61, 73, 87, 24, 22, 39, 51], ⟨467, true, (68821/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [62, 74, 88, 25, 46, 27, 26], ⟨167, true, (26477/200000)⟩⟩]
def state68 : List Endpoint := [⟨167, true, (26477/200000)⟩, ⟨467, true, (68821/500000)⟩, ⟨456, true, (180501/1000000)⟩, ⟨256, false, (538381/1000000)⟩, ⟨345, false, (280971/500000)⟩, ⟨135, false, (418597/500000)⟩, ⟨145, false, (284351/500000)⟩, ⟨134, false, (350759/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(2,6,5), 7, 2,4, true⟩, [3, 69, 22, 83, 60, 86], ⟨247, false, (217777/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 4,5, false⟩, [4, 70, 23, 84, 18, 3], ⟨457, true, (106107/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 4,8, true⟩, [5, 71, 24, 85, 87, 76, 73], ⟨478, true, (125129/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,1, false⟩, [6, 72, 25, 86, 87, 15], ⟨157, true, (49747/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,8, true⟩, [7, 73, 26, 87, 86, 34], ⟨578, true, (75339/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,2, false⟩, [64, 35, 85, 21, 43, 26], ⟨26, true, (42999/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [65, 36, 86, 22, 103, 99, 45], ⟨16, true, (487/5000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [66, 2, 56, 90, 103, 98, 18], ⟨79, true, (102003/1000000)⟩⟩]
def state69 : List Endpoint := [⟨79, true, (102003/1000000)⟩, ⟨16, true, (487/5000)⟩, ⟨26, true, (42999/250000)⟩, ⟨578, true, (75339/500000)⟩, ⟨157, true, (49747/500000)⟩, ⟨478, true, (125129/1000000)⟩, ⟨457, true, (106107/1000000)⟩, ⟨247, false, (217777/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 2,8, true⟩, [67, 3, 57, 91, 67], ⟨278, false, (148913/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [68, 4, 58, 92, 71, 13, 87], ⟨347, false, (133111/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,8, true⟩, [69, 5, 59, 93, 71, 67], ⟨378, false, (486283/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [70, 6, 60, 94, 92, 81, 43], ⟨179, true, (93249/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [2, 13, 88, 91, 30, 62], ⟨236, true, (109481/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,1, true⟩, [2, 61, 88, 89, 21, 23, 56], ⟨126, true, (259621/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [20, 10, 87, 12, 43, 60, 7], ⟨67, true, (15077/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [21, 11, 88, 13, 46, 60, 54], ⟨78, true, (166087/1000000)⟩⟩]
def state70 : List Endpoint := [⟨78, true, (166087/1000000)⟩, ⟨67, true, (15077/100000)⟩, ⟨126, true, (259621/1000000)⟩, ⟨236, true, (109481/1000000)⟩, ⟨179, true, (93249/1000000)⟩, ⟨378, false, (486283/1000000)⟩, ⟨347, false, (133111/250000)⟩, ⟨278, false, (148913/250000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨78, true, (166087/1000000)⟩, ⟨67, true, (15077/100000)⟩, ⟨126, true, (259621/1000000)⟩, ⟨236, true, (109481/1000000)⟩, ⟨179, true, (93249/1000000)⟩, ⟨347, false, (133111/250000)⟩, ⟨278, false, (148913/250000)⟩, ⟨79, true, (102003/1000000)⟩, ⟨26, true, (42999/250000)⟩, ⟨578, true, (75339/500000)⟩, ⟨157, true, (49747/500000)⟩, ⟨478, true, (125129/1000000)⟩, ⟨457, true, (106107/1000000)⟩, ⟨247, false, (217777/500000)⟩, ⟨167, true, (26477/200000)⟩, ⟨467, true, (68821/500000)⟩, ⟨456, true, (180501/1000000)⟩, ⟨256, false, (538381/1000000)⟩, ⟨135, false, (418597/500000)⟩, ⟨145, false, (284351/500000)⟩, ⟨134, false, (350759/500000)⟩, ⟨123, true, (59083/200000)⟩, ⟨358, true, (25571/125000)⟩, ⟨127, true, (185979/1000000)⟩, ⟨134, true, (215649/500000)⟩, ⟨256, true, (355723/1000000)⟩, ⟨234, true, (59083/200000)⟩, ⟨34, true, (19193/50000)⟩, ⟨47, true, (94793/1000000)⟩, ⟨178, true, (16431/100000)⟩, ⟨247, true, (234757/1000000)⟩, ⟨18, true, (103383/1000000)⟩, ⟨128, true, (445229/1000000)⟩, ⟨235, true, (129347/250000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 31, 32, 34, 36, 40, 43, 52, 55, 59, 60, 71, 72, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 113, 114] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [19, 10, 50, 12, 26, 33, 21], ⟨237, true, (165857/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [20, 11, 51, 13, 62, 59, 33], ⟨278, true, (377879/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [36, 45, 47, 11, 70, 33, 68], ⟨17, true, (94363/1000000)⟩⟩, ⟨.polynomial 31, [11, 68, 60], ⟨28, true, (89499/250000)⟩⟩, ⟨.polynomial 32, [71, 5, 50], ⟨56, true, (33677/100000)⟩⟩, ⟨.polynomial 33, [72, 5, 14], ⟨58, true, (81953/200000)⟩⟩, ⟨.polynomial 56, [9, 68, 62], ⟨234, true, (295481/1000000)⟩⟩, ⟨.polynomial 34, [6, 66, 61], ⟨235, true, (258857/500000)⟩⟩]
def state71 : List Endpoint := [⟨235, true, (258857/500000)⟩, ⟨234, true, (295481/1000000)⟩, ⟨58, true, (81953/200000)⟩, ⟨56, true, (33677/100000)⟩, ⟨28, true, (89499/250000)⟩, ⟨17, true, (94363/1000000)⟩, ⟨278, true, (377879/1000000)⟩, ⟨237, true, (165857/500000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 57, [38, 67, 20], ⟨245, true, (54233/125000)⟩⟩, ⟨.polynomial 36, [11, 66, 53], ⟨128, true, (445621/1000000)⟩⟩, ⟨.polynomial 37, [66, 63, 25], ⟨347, true, (161821/500000)⟩⟩, ⟨.polynomial 39, [21, 57, 25], ⟨156, true, (324879/1000000)⟩⟩, ⟨.polynomial 59, [22, 21, 41], ⟨158, true, (207241/500000)⟩⟩, ⟨.polynomial 41, [84, 7, 9, 81, 55], ⟨18, true, (2587/25000)⟩⟩, ⟨.polynomial 42, [85, 72, 10, 74, 50], ⟨25, true, (11503/62500)⟩⟩, ⟨.polynomial 43, [0, 72, 11, 40, 52], ⟨26, true, (86059/500000)⟩⟩]
def state72 : List Endpoint := [⟨26, true, (86059/500000)⟩, ⟨25, true, (11503/62500)⟩, ⟨18, true, (2587/25000)⟩, ⟨158, true, (207241/500000)⟩, ⟨156, true, (324879/1000000)⟩, ⟨347, true, (161821/500000)⟩, ⟨128, true, (445621/1000000)⟩, ⟨245, true, (54233/125000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 44, [9, 69, 15, 72, 21], ⟨236, true, (109549/1000000)⟩⟩, ⟨.polynomial 5, [10, 67, 80, 6, 37], ⟨247, true, (9399/40000)⟩⟩, ⟨.polynomial 68, [10, 69, 9, 40, 55], ⟨345, true, (40777/250000)⟩⟩, ⟨.polynomial 60, [10, 65, 78, 35, 36], ⟨457, true, (849/8000)⟩⟩, ⟨.polynomial 46, [80, 66, 79, 8, 37], ⟨157, true, (19903/200000)⟩⟩, ⟨.polynomial 73, [17, 72, 15, 82, 58], ⟨48, true, (43969/250000)⟩⟩, ⟨.polynomial 61, [16, 79, 87, 80, 63], ⟨568, true, (178341/1000000)⟩⟩, ⟨.polynomial 62, [84, 10, 13, 74, 60], ⟨148, true, (187153/1000000)⟩⟩]
def state73 : List Endpoint := [⟨148, true, (187153/1000000)⟩, ⟨568, true, (178341/1000000)⟩, ⟨48, true, (43969/250000)⟩, ⟨157, true, (19903/200000)⟩, ⟨457, true, (849/8000)⟩, ⟨345, true, (40777/250000)⟩, ⟨247, true, (9399/40000)⟩, ⟨236, true, (109549/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 9, [15, 89, 75, 8, 85, 19, 61], ⟨46, true, (179089/1000000)⟩⟩, ⟨.polynomial 47, [52, 84, 14, 10, 53, 17, 63], ⟨37, true, (52297/250000)⟩⟩, ⟨.polynomial 11, [50, 85, 76, 18, 15, 86, 64], ⟨137, true, (245743/1000000)⟩⟩, ⟨.polynomial 12, [77, 85, 38, 87, 3, 86, 65], ⟨178, true, (164321/1000000)⟩⟩, ⟨.polynomial 48, [81, 24, 29, 92, 2, 85, 34], ⟨36, true, (22419/200000)⟩⟩, ⟨.polynomial 70, [92, 82, 79, 12, 52, 85, 42], ⟨136, true, (153723/1000000)⟩⟩, ⟨.polynomial 74, [100, 80, 98, 19, 99, 10, 48], ⟨47, true, (94887/1000000)⟩⟩, ⟨.polynomial 71, [22, 75, 82, 33, 92, 19, 68], ⟨146, true, (2888/15625)⟩⟩]
def state74 : List Endpoint := [⟨146, true, (2888/15625)⟩, ⟨47, true, (94887/1000000)⟩, ⟨136, true, (153723/1000000)⟩, ⟨36, true, (22419/200000)⟩, ⟨178, true, (164321/1000000)⟩, ⟨137, true, (245743/1000000)⟩, ⟨37, true, (52297/250000)⟩, ⟨46, true, (179089/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨146, true, (2888/15625)⟩, ⟨47, true, (94887/1000000)⟩, ⟨136, true, (153723/1000000)⟩, ⟨36, true, (22419/200000)⟩, ⟨178, true, (164321/1000000)⟩, ⟨137, true, (245743/1000000)⟩, ⟨46, true, (179089/1000000)⟩, ⟨568, true, (178341/1000000)⟩, ⟨48, true, (43969/250000)⟩, ⟨157, true, (19903/200000)⟩, ⟨457, true, (849/8000)⟩, ⟨345, true, (40777/250000)⟩, ⟨247, true, (9399/40000)⟩, ⟨236, true, (109549/1000000)⟩, ⟨26, true, (86059/500000)⟩, ⟨25, true, (11503/62500)⟩, ⟨18, true, (2587/25000)⟩, ⟨347, true, (161821/500000)⟩, ⟨128, true, (445621/1000000)⟩, ⟨235, true, (258857/500000)⟩, ⟨234, true, (295481/1000000)⟩, ⟨58, true, (81953/200000)⟩, ⟨56, true, (33677/100000)⟩, ⟨17, true, (94363/1000000)⟩, ⟨278, true, (377879/1000000)⟩, ⟨237, true, (165857/500000)⟩, ⟨179, true, (93249/1000000)⟩, ⟨79, true, (102003/1000000)⟩, ⟨478, true, (125129/1000000)⟩, ⟨167, true, (26477/200000)⟩, ⟨467, true, (68821/500000)⟩, ⟨134, false, (350759/500000)⟩, ⟨123, true, (59083/200000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 24, 25, 26, 27, 29, 30, 31, 36, 39, 43, 46, 47, 52, 53, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 63, [20, 29, 60, 50, 32, 30, 31], ⟨267, true, (42497/250000)⟩⟩, ⟨.polynomial 16, [58, 41, 19, 43, 56, 27, 34], ⟨279, true, (77157/500000)⟩⟩, ⟨.polynomial 17, [16, 64, 56], ⟨28, true, (179059/500000)⟩⟩, ⟨.polynomial 18, [6, 9, 56], ⟨34, true, (48023/125000)⟩⟩, ⟨.polynomial 64, [5, 68, 14], ⟨45, true, (73503/250000)⟩⟩, ⟨.polynomial 51, [18, 64, 58], ⟨234, true, (295549/1000000)⟩⟩, ⟨.polynomial 21, [18, 62, 16], ⟨245, true, (4341/10000)⟩⟩, ⟨.polynomial 22, [63, 6, 50], ⟨256, true, (88997/250000)⟩⟩]
def state75 : List Endpoint := [⟨256, true, (88997/250000)⟩, ⟨245, true, (4341/10000)⟩, ⟨234, true, (295549/1000000)⟩, ⟨45, true, (73503/250000)⟩, ⟨34, true, (48023/125000)⟩, ⟨28, true, (179059/500000)⟩, ⟨279, true, (77157/500000)⟩, ⟨267, true, (42497/250000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 72, [61, 10, 8], ⟨134, true, (86311/200000)⟩⟩, ⟨.polynomial 65, [60, 14, 18], ⟨135, true, (219129/500000)⟩⟩, ⟨.polynomial 53, [20, 57, 19], ⟨145, true, (3733/12500)⟩⟩, ⟨.polynomial 54, [20, 54, 40], ⟨156, true, (3249/10000)⟩⟩, ⟨.polynomial 27, [6], ⟨123, true, (295549/1000000)⟩⟩, ⟨.polynomial 28, [2], ⟨134, false, (8767/12500)⟩⟩, ⟨.polynomial 28, [5], ⟨145, false, (113689/200000)⟩⟩, ⟨.polynomial 67, [26], ⟨135, false, (209223/250000)⟩⟩]
def state76 : List Endpoint := [⟨135, false, (209223/250000)⟩, ⟨145, false, (113689/200000)⟩, ⟨134, false, (8767/12500)⟩, ⟨123, true, (295549/1000000)⟩, ⟨156, true, (3249/10000)⟩, ⟨145, true, (3733/12500)⟩, ⟨135, true, (219129/500000)⟩, ⟨134, true, (86311/200000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 67, [6], ⟨345, false, (280871/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,5, false⟩, [56, 71, 79, 31, 32, 52], ⟨256, false, (269181/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [57, 72, 80, 32, 13, 11, 66], ⟨456, true, (11287/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [58, 73, 81, 33, 46, 17, 59], ⟨679, true, (104361/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [58, 69, 82, 23, 21, 37, 48], ⟨467, true, (137737/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [59, 70, 83, 24, 44, 26, 25], ⟨167, true, (66223/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 4,5, false⟩, [4, 65, 21, 78, 15, 3], ⟨457, true, (21237/200000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 4,8, true⟩, [5, 66, 22, 79, 81, 71, 68], ⟨478, true, (12513/100000)⟩⟩]
def state77 : List Endpoint := [⟨478, true, (12513/100000)⟩, ⟨457, true, (21237/200000)⟩, ⟨167, true, (66223/500000)⟩, ⟨467, true, (137737/1000000)⟩, ⟨679, true, (104361/1000000)⟩, ⟨456, true, (11287/62500)⟩, ⟨256, false, (269181/500000)⟩, ⟨345, false, (280871/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(2,6,5), 7, 5,1, false⟩, [6, 67, 23, 80, 81, 12], ⟨157, true, (49761/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,8, true⟩, [7, 68, 24, 81, 80, 32], ⟨578, true, (150693/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,2, false⟩, [61, 33, 80, 18, 41, 23], ⟨26, true, (86141/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [62, 34, 81, 19, 95, 92, 43], ⟨16, true, (24361/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,8, true⟩, [63, 2, 52, 84, 63], ⟨278, false, (595637/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [64, 3, 53, 85, 66, 12, 81], ⟨347, false, (133081/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [0, 9, 80, 83, 24, 55], ⟨236, true, (54793/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [16, 6, 78, 8, 37, 53, 3], ⟨67, true, (37723/250000)⟩⟩]
def state78 : List Endpoint := [⟨67, true, (37723/250000)⟩, ⟨236, true, (54793/500000)⟩, ⟨347, false, (133081/250000)⟩, ⟨278, false, (595637/1000000)⟩, ⟨16, true, (24361/250000)⟩, ⟨26, true, (86141/500000)⟩, ⟨578, true, (150693/1000000)⟩, ⟨157, true, (49761/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨67, true, (37723/250000)⟩, ⟨236, true, (54793/500000)⟩, ⟨347, false, (133081/250000)⟩, ⟨278, false, (595637/1000000)⟩, ⟨26, true, (86141/500000)⟩, ⟨578, true, (150693/1000000)⟩, ⟨157, true, (49761/500000)⟩, ⟨478, true, (12513/100000)⟩, ⟨457, true, (21237/200000)⟩, ⟨167, true, (66223/500000)⟩, ⟨467, true, (137737/1000000)⟩, ⟨679, true, (104361/1000000)⟩, ⟨456, true, (11287/62500)⟩, ⟨256, false, (269181/500000)⟩, ⟨135, false, (209223/250000)⟩, ⟨145, false, (113689/200000)⟩, ⟨134, false, (8767/12500)⟩, ⟨123, true, (295549/1000000)⟩, ⟨134, true, (86311/200000)⟩, ⟨256, true, (88997/250000)⟩, ⟨234, true, (295549/1000000)⟩, ⟨34, true, (48023/125000)⟩, ⟨47, true, (94887/1000000)⟩, ⟨568, true, (178341/1000000)⟩, ⟨48, true, (43969/250000)⟩, ⟨247, true, (9399/40000)⟩, ⟨18, true, (2587/25000)⟩, ⟨128, true, (445621/1000000)⟩, ⟨235, true, (258857/500000)⟩, ⟨58, true, (81953/200000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 23, 24, 26, 28, 33, 39, 40, 44, 48, 50, 51, 53, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [15, 6, 42, 8, 24, 29, 26], ⟨78, true, (20783/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [16, 7, 43, 9, 21, 29, 18], ⟨237, true, (41487/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,8, false⟩, [17, 8, 44, 10, 54, 51, 29], ⟨278, true, (18901/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [18, 9, 45, 11, 43, 26, 39], ⟨678, true, (53481/500000)⟩⟩, ⟨.polynomial 31, [8, 60, 52], ⟨28, true, (179141/500000)⟩⟩, ⟨.polynomial 33, [63, 4, 10], ⟨58, true, (409957/1000000)⟩⟩, ⟨.polynomial 56, [7, 59, 53], ⟨234, true, (147793/500000)⟩⟩, ⟨.polynomial 34, [5, 57, 52], ⟨235, true, (64737/125000)⟩⟩]
def state79 : List Endpoint := [⟨235, true, (64737/125000)⟩, ⟨234, true, (147793/500000)⟩, ⟨58, true, (409957/1000000)⟩, ⟨28, true, (179141/500000)⟩, ⟨678, true, (53481/500000)⟩, ⟨278, true, (18901/50000)⟩, ⟨237, true, (41487/125000)⟩, ⟨78, true, (20783/125000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 57, [33, 58, 16], ⟨245, true, (5427/12500)⟩⟩, ⟨.polynomial 37, [56, 53, 19], ⟨347, true, (323737/1000000)⟩⟩, ⟨.polynomial 38, [54, 53, 6], ⟨378, true, (146481/500000)⟩⟩, ⟨.polynomial 39, [17, 49, 20], ⟨156, true, (40621/125000)⟩⟩, ⟨.polynomial 40, [50, 49, 23], ⟨569, true, (290361/1000000)⟩⟩, ⟨.polynomial 42, [75, 62, 8, 64, 43], ⟨25, true, (184133/1000000)⟩⟩, ⟨.polynomial 43, [0, 62, 9, 33, 45], ⟨26, true, (172361/1000000)⟩⟩, ⟨.polynomial 44, [8, 59, 13, 62, 17], ⟨236, true, (13703/125000)⟩⟩]
def state80 : List Endpoint := [⟨236, true, (13703/125000)⟩, ⟨26, true, (172361/1000000)⟩, ⟨25, true, (184133/1000000)⟩, ⟨569, true, (290361/1000000)⟩, ⟨156, true, (40621/125000)⟩, ⟨378, true, (146481/500000)⟩, ⟨347, true, (323737/1000000)⟩, ⟨245, true, (5427/12500)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 60, [7, 54, 66, 28, 29], ⟨457, true, (26549/250000)⟩⟩, ⟨.polynomial 46, [68, 55, 67, 5, 30], ⟨157, true, (49767/500000)⟩⟩, ⟨.polynomial 61, [12, 66, 74, 67, 53], ⟨568, true, (44593/250000)⟩⟩, ⟨.polynomial 47, [40, 69, 9, 5, 41, 11, 51], ⟨37, true, (209393/1000000)⟩⟩, ⟨.polynomial 11, [38, 70, 62, 12, 10, 71, 52], ⟨137, true, (245837/1000000)⟩⟩, ⟨.polynomial 48, [65, 16, 21, 76, 1, 69, 24], ⟨36, true, (112193/1000000)⟩⟩, ⟨.polynomial 74, [83, 64, 81, 12, 82, 5, 36], ⟨47, true, (4747/50000)⟩⟩, ⟨.polynomial 63, [16, 32, 77, 67, 40, 33, 39], ⟨267, true, (85069/500000)⟩⟩]
def state81 : List Endpoint := [⟨267, true, (85069/500000)⟩, ⟨47, true, (4747/50000)⟩, ⟨36, true, (112193/1000000)⟩, ⟨137, true, (245837/1000000)⟩, ⟨37, true, (209393/1000000)⟩, ⟨568, true, (44593/250000)⟩, ⟨157, true, (49767/500000)⟩, ⟨457, true, (26549/250000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨267, true, (85069/500000)⟩, ⟨47, true, (4747/50000)⟩, ⟨36, true, (112193/1000000)⟩, ⟨137, true, (245837/1000000)⟩, ⟨568, true, (44593/250000)⟩, ⟨157, true, (49767/500000)⟩, ⟨457, true, (26549/250000)⟩, ⟨236, true, (13703/125000)⟩, ⟨26, true, (172361/1000000)⟩, ⟨25, true, (184133/1000000)⟩, ⟨569, true, (290361/1000000)⟩, ⟨378, true, (146481/500000)⟩, ⟨347, true, (323737/1000000)⟩, ⟨235, true, (64737/125000)⟩, ⟨278, true, (18901/50000)⟩, ⟨237, true, (41487/125000)⟩, ⟨478, true, (12513/100000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 21, 22, 31, 55, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 80, 81, 86, 87] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 17, [8, 37, 32], ⟨28, true, (358361/1000000)⟩⟩, ⟨.polynomial 76, [3, 38, 28], ⟨38, true, (298193/1000000)⟩⟩, ⟨.polynomial 51, [9, 38, 33], ⟨234, true, (36953/125000)⟩⟩, ⟨.polynomial 22, [37, 3, 25], ⟨256, true, (178069/500000)⟩⟩, ⟨.polynomial 65, [33, 7, 9], ⟨135, true, (438371/1000000)⟩⟩, ⟨.polynomial 53, [11, 31, 10], ⟨145, true, (29873/100000)⟩⟩, ⟨.polynomial 28, [0], ⟨134, false, (70127/100000)⟩⟩, ⟨.polynomial 67, [2], ⟨345, false, (561629/1000000)⟩⟩]
def state82 : List Endpoint := [⟨345, false, (561629/1000000)⟩, ⟨134, false, (70127/100000)⟩, ⟨145, true, (29873/100000)⟩, ⟨135, true, (438371/1000000)⟩, ⟨256, true, (178069/500000)⟩, ⟨234, true, (36953/125000)⟩, ⟨38, true, (298193/1000000)⟩, ⟨28, true, (358361/1000000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 2,5, false⟩, [28, 40, 45, 16, 17, 25], ⟨256, false, (134587/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [28, 36, 46, 11, 10, 21, 25], ⟨467, true, (2153/15625)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,8, true⟩, [1, 32, 10, 44, 43, 14], ⟨578, true, (75351/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,2, false⟩, [28, 15, 43, 7, 20, 10], ⟨26, true, (172459/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [29, 1, 26, 46, 30, 4, 42], ⟨347, false, (532257/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [0, 3, 41, 44, 10, 28], ⟨236, true, (21929/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [1, 4, 42, 45, 7, 40], ⟨146, false, (219979/500000)⟩⟩]
def state83 : List Endpoint := [⟨146, false, (219979/500000)⟩, ⟨236, true, (21929/200000)⟩, ⟨347, false, (532257/1000000)⟩, ⟨26, true, (172459/1000000)⟩, ⟨578, true, (75351/500000)⟩, ⟨467, true, (2153/15625)⟩, ⟨256, false, (134587/250000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-358361/1000000),[])]
def factor1 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-36953/125000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[1]), ((-64737/125000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-279/1000),[])]
def factor4 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-347/500),[])]
def factor5 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((70127/100000),[])]
def factor6 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-21929/200000),[])]
def factor7 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-290361/1000000),[])]
def factor9 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-323737/1000000),[])]
def factor10 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-85069/500000),[])]
def factor11 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-178069/500000),[])]
def factor16 : Polynomial := [(1,[5]),(-1,[3])]
def factor17 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation23
def factor23 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (3,4,5,9) [6, 7] false
end CoordinateRelation24
def factor24 : Polynomial := [((32/125),[]), (-1,[3, 4]), (1,[2, 3]), (1,[4, 13]), (-1,[2, 13]), (-1,[12])]
namespace CoordinateRelation25
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation25
def factor25 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor26 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-298193/1000000),[])]
def factor29 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor34 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[6, 9]), (-1,[2, 9]), (-1,[7, 8]), (1,[2, 7]), ((-93/1000),[])]
def factor36 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation38
def rel : Relation := Relation.quad (3,4,5,7) [6] false
end CoordinateRelation38
def factor38 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[2, 3]), (1,[4, 9]), (-1,[2, 9]), (-1,[8])]
namespace CoordinateRelation39
def rel : Relation := Relation.quad (4,5,9,8) [7] false
end CoordinateRelation39
def factor39 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (-1,[10, 13]), (1,[3, 10]), (1,[11, 12]), (-1,[11])]
namespace CoordinateRelation40
def terms : SignedPoly := earSupportTerms (1,0,2,6,4) true (1681/1600)
end CoordinateRelation40
def factor40 : Polynomial := [((-610667/1000000),[5]), ((610667/1000000),[0]), ((1681/1600),[5, 6]), ((-1681/1600),[0, 6])]
def factor41 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-146481/500000),[])]
namespace CoordinateRelation42
def rel : Relation := Relation.quad (3,8,4,7) [6] false
end CoordinateRelation42
def factor42 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (-1,[11]), (1,[2, 11]), (1,[3, 10]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state83, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (358361/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((358361/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (36953/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((36953/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (64737/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((64737/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨258, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (70127/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((70127/100000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (21929/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((21929/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (290361/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((290361/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (323737/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((323737/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (85069/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((85069/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (178069/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((178069/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation23.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation23.rel.index facts true).getD [] = (CoordinateRelation23.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.rel.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,4,5,9) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation24.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation24.rel.index facts true).getD [] = (CoordinateRelation24.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.rel.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation25.terms (by simpa [CoordinateRelation25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (298193/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((298193/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,4,5,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation38.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation38.rel.index facts true).getD [] = (CoordinateRelation38.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation38.rel.terms) hs (by decide +kernel) hr
    unfold factor38
    norm_num [CoordinateRelation38.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,9,8) [7] false (by decide +kernel)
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
  · have hr := ear_support_clause hs 1 0 2 6 4 true (3049/10000) (519/1250) (3049/10000) (1681/1600)
      (by decide +kernel) (by norm_num)
      (square_floor hs (1,0,2) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨12, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,6) true (519/1250) (172459/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨26, true, (172459/1000000)⟩) (by decide +kernel)))
      (square_floor hs (2,6,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨246, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation40.terms) hs (by decide +kernel) hr
    have hU := hb (⟨146, false, (219979/500000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,6)) ≤ (((219979/500000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,4,1)) :=
      Bracket.read_sound (b := (0,4,1)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,4,1)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor40
    norm_num [CoordinateRelation40.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨378, true, (146481/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((146481/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,4,7) [6] false (by decide +kernel)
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

def terminalBox : Box := [((160773/500000),(98821/250000)), ((100063/500000),(26267/125000)), ((790071/1000000),(164019/200000)), ((121493/200000),(153791/250000)), ((567683/1000000),(153791/250000)), ((348157/500000),(786253/1000000)), ((165221/250000),(401559/500000)), ((233689/1000000),(310843/1000000)), ((517011/1000000),(268371/500000)), ((348343/500000),(809491/1000000)), ((98999/100000),1), ((205087/1000000),(119657/500000)), ((100063/500000),(26507/125000)), ((86641/100000),(467307/500000))]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(144657/500000)), ((641401/1000000),(220/251)), ((441819/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((26611/100000),(220/251)), ((31/251),(309651/500000)), ((7419/50000),(77039/100000)), ((258709/500000),(220/251)), ((311303/500000),1), ((31/251),(558181/1000000)), ((31/251),(516207/1000000)), ((611627/1000000),1)]
def cutGroup0 : List Cut := [⟨0,10,true,(311303/500000)⟩, ⟨1,1,false,(269607/500000)⟩, ⟨1,2,true,(230393/500000)⟩, ⟨2,1,false,(358599/1000000)⟩, ⟨2,2,true,(641401/1000000)⟩, ⟨3,3,true,(441819/1000000)⟩, ⟨3,11,false,(558181/1000000)⟩, ⟨4,1,false,(144657/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmmp.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(144657/500000)), ((641401/1000000),(220/251)), ((441819/1000000),(171211/200000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((1287/4000),(873047/1000000)), ((145613/1000000),(614389/1000000)), ((7419/50000),(630389/1000000)), ((13/25),(220/251)), ((85467/100000),1), ((31/251),(558181/1000000)), ((31/251),(516207/1000000)), ((611627/1000000),1)]
def cutGroup1 : List Cut := [⟨4,10,true,(85467/100000)⟩, ⟨5,3,false,(171211/200000)⟩, ⟨6,7,true,(145613/1000000)⟩, ⟨7,6,false,(873047/1000000)⟩, ⟨8,7,false,(614389/1000000)⟩, ⟨9,8,false,(630389/1000000)⟩, ⟨10,6,true,(1287/4000)⟩, ⟨11,9,true,(13/25)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(31657/55000)), ((31/251),(144657/500000)), ((641401/1000000),(873047/1000000)), ((441819/1000000),(171211/200000)), ((23343/55000),(873047/1000000)), ((441819/1000000),(35037/40000)), ((26173/50000),(873047/1000000)), ((145613/1000000),(59623/125000)), ((18649/50000),(630389/1000000)), ((13/25),(220/251)), ((85467/100000),1), ((31/251),(558181/1000000)), ((31/251),(516207/1000000)), ((611627/1000000),1)]
def cutGroup2 : List Cut := [⟨12,7,false,(59623/125000)⟩, ⟨13,6,true,(381233/1000000)⟩, ⟨14,8,true,(18649/50000)⟩, ⟨15,6,true,(26173/50000)⟩, ⟨16,5,true,(441819/1000000)⟩, ⟨17,2,false,(873047/1000000)⟩, ⟨18,4,false,(873047/1000000)⟩, ⟨19,5,false,(35037/40000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(22179/40000)), ((123601/1000000),(144657/500000)), ((641401/1000000),(873047/1000000)), ((265107/500000),(171211/200000)), ((441819/1000000),(873047/1000000)), ((265107/500000),(35037/40000)), ((26173/50000),(873047/1000000)), ((145613/1000000),(59623/125000)), ((18649/50000),(630389/1000000)), ((13/25),(220/251)), ((85467/100000),1), ((31/251),(558181/1000000)), ((123601/1000000),(14593/40000)), ((611627/1000000),1)]
def cutGroup3 : List Cut := [⟨20,12,true,(123601/1000000)⟩, ⟨21,0,false,(22179/40000)⟩, ⟨21,1,true,(123601/1000000)⟩, ⟨21,5,true,(111239/250000)⟩, ⟨22,4,true,(441819/1000000)⟩, ⟨23,3,true,(265107/500000)⟩, ⟨24,12,false,(14593/40000)⟩, ⟨25,5,true,(265107/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((34627/125000),(22179/40000)), ((77641/500000),(144657/500000)), ((336589/500000),(873047/1000000)), ((265107/500000),(171211/200000)), ((441819/1000000),(873047/1000000)), ((299233/500000),(35037/40000)), ((26173/50000),(873047/1000000)), ((145613/1000000),(59623/125000)), ((18649/50000),(630389/1000000)), ((13/25),(220/251)), ((85467/100000),1), ((154909/1000000),(65721/125000)), ((77641/500000),(14593/40000)), ((611627/1000000),1)]
def cutGroup4 : List Cut := [⟨26,0,true,(124091/1000000)⟩, ⟨0,0,true,(34627/125000)⟩, ⟨27,1,true,(77641/500000)⟩, ⟨27,5,true,(299233/500000)⟩, ⟨28,11,true,(154909/1000000)⟩, ⟨29,12,true,(77641/500000)⟩, ⟨2,2,true,(336589/500000)⟩, ⟨3,11,false,(65721/125000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((34627/125000),(22179/40000)), ((77641/500000),(17569/62500)), ((336589/500000),(867361/1000000)), ((265107/500000),(751181/1000000)), ((441819/1000000),(873047/1000000)), ((299233/500000),(27201/31250)), ((26173/50000),(873047/1000000)), ((76989/500000),(59623/125000)), ((18649/50000),(630389/1000000)), ((13/25),(220/251)), ((893669/1000000),1), ((154909/1000000),(65721/125000)), ((77641/500000),(14593/40000)), ((776407/1000000),1)]
def cutGroup5 : List Cut := [⟨4,1,false,(17569/62500)⟩, ⟨4,10,true,(893669/1000000)⟩, ⟨30,2,false,(867361/1000000)⟩, ⟨5,3,false,(751181/1000000)⟩, ⟨31,13,true,(133313/200000)⟩, ⟨32,5,false,(27201/31250)⟩, ⟨32,13,true,(776407/1000000)⟩, ⟨6,7,true,(76989/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((34627/125000),(22179/40000)), ((77641/500000),(17569/62500)), ((336589/500000),(867361/1000000)), ((265107/500000),(751181/1000000)), ((441819/1000000),(729367/1000000)), ((299233/500000),(27201/31250)), ((576659/1000000),(827779/1000000)), ((76989/500000),(444921/1000000)), ((18649/50000),(620913/1000000)), ((649087/1000000),(27201/31250)), ((893669/1000000),1), ((154909/1000000),(65721/125000)), ((77641/500000),(14593/40000)), ((776407/1000000),1)]
def cutGroup6 : List Cut := [⟨7,6,false,(844031/1000000)⟩, ⟨33,6,false,(827779/1000000)⟩, ⟨34,9,false,(27201/31250)⟩, ⟨9,8,false,(620913/1000000)⟩, ⟨35,6,true,(576659/1000000)⟩, ⟨11,9,true,(649087/1000000)⟩, ⟨12,7,false,(444921/1000000)⟩, ⟨14,4,false,(729367/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((34627/125000),(253583/500000)), ((82889/500000),(17569/62500)), ((336589/500000),(844031/1000000)), ((265107/500000),(751181/1000000)), ((441819/1000000),(729367/1000000)), ((299233/500000),(209501/250000)), ((576659/1000000),(827779/1000000)), ((18737/100000),(444921/1000000)), ((434269/1000000),(620913/1000000)), ((649087/1000000),(27201/31250)), ((893669/1000000),1), ((154909/1000000),(466623/1000000)), ((82889/500000),(14593/40000)), ((776407/1000000),1)]
def cutGroup7 : List Cut := [⟨14,8,true,(434269/1000000)⟩, ⟨36,7,true,(18737/100000)⟩, ⟨17,2,false,(844031/1000000)⟩, ⟨17,11,false,(466623/1000000)⟩, ⟨19,5,false,(209501/250000)⟩, ⟨20,12,true,(82889/500000)⟩, ⟨21,0,false,(253583/500000)⟩, ⟨21,1,true,(82889/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((34627/125000),(489969/1000000)), ((82889/500000),(17569/62500)), ((336589/500000),(844031/1000000)), ((141797/250000),(729367/1000000)), ((265107/500000),(729367/1000000)), ((303927/500000),(209501/250000)), ((576659/1000000),(827779/1000000)), ((18737/100000),(444921/1000000)), ((434269/1000000),(288097/500000)), ((649087/1000000),(27201/31250)), ((893669/1000000),1), ((154909/1000000),(45251/100000)), ((82889/500000),(876/3125)), ((776407/1000000),1)]
def cutGroup8 : List Cut := [⟨21,5,true,(303927/500000)⟩, ⟨22,3,false,(729367/1000000)⟩, ⟨22,4,true,(265107/500000)⟩, ⟨37,0,false,(489969/1000000)⟩, ⟨23,3,true,(141797/250000)⟩, ⟨38,8,false,(288097/500000)⟩, ⟨24,12,false,(876/3125)⟩, ⟨39,11,false,(45251/100000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((160773/500000),(489969/1000000)), ((22509/125000),(17569/62500)), ((43623/62500),(844031/1000000)), ((141797/250000),(729367/1000000)), ((265107/500000),(729367/1000000)), ((653309/1000000),(209501/250000)), ((581241/1000000),(827779/1000000)), ((18737/100000),(444921/1000000)), ((434269/1000000),(288097/500000)), ((649087/1000000),(27201/31250)), ((893669/1000000),1), ((205087/1000000),(45251/100000)), ((22509/125000),(876/3125)), ((776407/1000000),1)]
def cutGroup9 : List Cut := [⟨40,6,true,(581241/1000000)⟩, ⟨0,0,true,(160773/500000)⟩, ⟨27,1,true,(22509/125000)⟩, ⟨27,5,true,(20387/31250)⟩, ⟨28,11,true,(205087/1000000)⟩, ⟨29,5,true,(653309/1000000)⟩, ⟨29,12,true,(22509/125000)⟩, ⟨2,2,true,(43623/62500)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((160773/500000),(489969/1000000)), ((22509/125000),(248153/1000000)), ((43623/62500),(411307/500000)), ((141797/250000),(28881/40000)), ((265107/500000),(729367/1000000)), ((653309/1000000),(830693/1000000)), ((581241/1000000),(827779/1000000)), ((18737/100000),(444921/1000000)), ((434269/1000000),(288097/500000)), ((649087/1000000),(27201/31250)), ((945881/1000000),1), ((205087/1000000),(359649/1000000)), ((22509/125000),(876/3125)), ((86641/100000),1)]
def cutGroup10 : List Cut := [⟨3,11,false,(194547/500000)⟩, ⟨4,1,false,(248153/1000000)⟩, ⟨4,10,true,(945881/1000000)⟩, ⟨4,11,false,(359649/1000000)⟩, ⟨30,2,false,(411307/500000)⟩, ⟨5,3,false,(28881/40000)⟩, ⟨32,5,false,(830693/1000000)⟩, ⟨32,13,true,(86641/100000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((160773/500000),(489969/1000000)), ((22509/125000),(248153/1000000)), ((43623/62500),(411307/500000)), ((141797/250000),(28881/40000)), ((265107/500000),(153791/250000)), ((653309/1000000),(830693/1000000)), ((165221/250000),(401559/500000)), ((18737/100000),(310843/1000000)), ((434269/1000000),(288097/500000)), ((348343/500000),(830693/1000000)), ((945881/1000000),1), ((205087/1000000),(359649/1000000)), ((22509/125000),(876/3125)), ((86641/100000),1)]
def cutGroup11 : List Cut := [⟨7,6,false,(164019/200000)⟩, ⟨33,6,false,(401559/500000)⟩, ⟨41,9,true,(327983/500000)⟩, ⟨34,9,false,(830693/1000000)⟩, ⟨35,6,true,(165221/250000)⟩, ⟨11,9,true,(348343/500000)⟩, ⟨12,7,false,(310843/1000000)⟩, ⟨14,4,false,(153791/250000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((160773/500000),(82297/200000)), ((22509/125000),(248153/1000000)), ((43623/62500),(164019/200000)), ((141797/250000),(28881/40000)), ((265107/500000),(153791/250000)), ((653309/1000000),(786253/1000000)), ((165221/250000),(401559/500000)), ((233689/1000000),(310843/1000000)), ((517011/1000000),(288097/500000)), ((348343/500000),(830693/1000000)), ((945881/1000000),1), ((205087/1000000),(85229/250000)), ((100063/500000),(876/3125)), ((86641/100000),1)]
def cutGroup12 : List Cut := [⟨14,8,true,(517011/1000000)⟩, ⟨36,7,true,(233689/1000000)⟩, ⟨36,11,false,(85229/250000)⟩, ⟨17,2,false,(164019/200000)⟩, ⟨19,5,false,(786253/1000000)⟩, ⟨20,0,false,(45449/100000)⟩, ⟨20,12,true,(100063/500000)⟩, ⟨21,0,false,(82297/200000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((160773/500000),(98821/250000)), ((100063/500000),(26267/125000)), ((790071/1000000),(164019/200000)), ((121493/200000),(153791/250000)), ((141797/250000),(153791/250000)), ((348157/500000),(786253/1000000)), ((165221/250000),(401559/500000)), ((233689/1000000),(310843/1000000)), ((517011/1000000),(288097/500000)), ((348343/500000),(830693/1000000)), ((945881/1000000),1), ((205087/1000000),(85229/250000)), ((100063/500000),(876/3125)), ((86641/100000),1)]
def cutGroup13 : List Cut := [⟨21,1,true,(100063/500000)⟩, ⟨21,5,true,(348157/500000)⟩, ⟨22,3,false,(153791/250000)⟩, ⟨22,4,true,(141797/250000)⟩, ⟨37,0,false,(98821/250000)⟩, ⟨23,1,false,(26267/125000)⟩, ⟨23,2,true,(790071/1000000)⟩, ⟨23,3,true,(121493/200000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def cutGroup14 : List Cut := [⟨23,10,true,(98999/100000)⟩, ⟨23,11,false,(119657/500000)⟩, ⟨38,8,false,(268371/500000)⟩, ⟨38,9,false,(809491/1000000)⟩, ⟨24,4,true,(567683/1000000)⟩, ⟨24,12,false,(26507/125000)⟩, ⟨24,13,false,(467307/500000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state83, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck13
  have hbox := refineBox_sound hbox hf cutCheck14
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state83, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor42.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor42 (by simp [coordinateFactors])) (by decide +kernel)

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
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBPR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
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
  exact coordinate_false p hbox hs hstate83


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
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : False := by
  have hbox := BoundsRpmmmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmmpmmm
