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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRFSBoundsRpmmmm

/-! The scalar contradiction of the CR/FS route Rpmmmmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmmmmmm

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

def facts : List SFact := [Bracket.fact (8,9,6) true, Bracket.fact (8,9,7) false, Bracket.fact (3,5,7) true, Bracket.fact (7,8,1) false, Bracket.fact (6,9,0) true, Bracket.fact (6,9,4) false, Bracket.fact (7,2,4) true, Bracket.fact (7,2,9) false, Bracket.fact (6,2,1) false, Bracket.fact (6,2,9) false, Bracket.fact (6,2,5) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (6,0,4) false, Bracket.fact (2,6,8) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) false, Bracket.fact (3,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) false :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-23761574033/690250000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((491970797517/7843750000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((48081213267/627500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((541312141267/7843750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  let tb12 := (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,2,9) false) :: (Bracket.fact (6,2,5) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (6,0,4) false) :: (Bracket.fact (2,6,8) false) :: tb4
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .central false, .hull 4, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨2, .hull 6, .central false, .hull 3, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨5, .central false, .hull 4, .hull 5, false, false⟩, ⟨6, .central false, .hull 3, .hull 4, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩]) ht4 (by rfl)
  let tb17 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,2,4) true) :: (Bracket.fact (7,2,9) false) :: tb12
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .hull 5, .central true, .hull 3, false, true⟩, ⟨4, .central false, .hull 2, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht12 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 2 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (8,5,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (3,5,7) true
    change 0 < sarea (W 3) (W 5) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (3,5,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (8,9,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 6) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,3,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (8,9,7) false
    exact h
  let tb19 := (Bracket.fact (8,9,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (8,9,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 6) (V 3) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 6 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 3 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,5,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (5,9,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (8,9,6) true
    change 0 < sarea (W 8) (W 9) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (8,9,6) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨358, false, (31657/55000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (332981149811/605000000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (44601930313/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((44601930313/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (332981149811/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((332981149811/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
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
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [[(1,[25, 18]), (-1,[12, 58]), (-1,[28, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,5,8⟩
def clause : Clause := [[(-1,[23, 258]), (-1,[25, 238]), (1,[28, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(1,[345, 136]), (-1,[134, 356]), (-1,[346, 135])]]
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
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(-1,[25, 578]), (1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,2,3,7,8⟩
def clause : Clause := [[(1,[235, 578]), (-1,[257, 358]), (-1,[258, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,2,1,8,9⟩
def clause : Clause := [[(-1,[125, 589]), (-1,[258, 159]), (1,[259, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,2,5,6,7⟩
def clause : Clause := [[(-1,[258, 678]), (-1,[268, 578]), (1,[278, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(-1,[256, 89]), (-1,[569, 28]), (1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 8 3 5 6 9
def clause : Clause := [[(-1,[356, 89]), (-1,[569, 38]), (1,[369, 58]), (-1,[359, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 5 3 7 8 9
def clause : Clause := [[(-1,[378, 259]), (-1,[789, 235]), (-1,[389, 257]), (1,[379, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(1,[67, 358]), (-1,[678, 35]), (-1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 5 0 6 8 9
def clause : Clause := [[(-1,[68, 359]), (-1,[689, 35]), (-1,[89, 356]), (1,[69, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 1 2 5 6 7
def clause : Clause := [[(-1,[256, 147]), (-1,[567, 124]), (1,[267, 145]), (-1,[257, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 5 8 0 2 4 6
def clause : Clause := [[(-1,[24, 568]), (-1,[246, 58]), (1,[46, 258]), (-1,[26, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 9 2 4 5 8
def clause : Clause := [[(-1,[245, 689]), (-1,[458, 269]), (1,[258, 469]), (-1,[248, 569])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(1,[256]), (-1,[267]), (-1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,5,6,8)
def clause : Clause := [[(-1,[356]), (-1,[368]), (1,[358]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := earSupportTerms (2,3,4,9,1) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,5,6) 7
def clause : Clause := [[(1,[256]), (-1,[257]), (-1,[567]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (3,5,8) 6
def clause : Clause := [[(1,[358]), (-1,[356]), (-1,[568]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨3,2,4,5,6⟩
def clause : Clause := [[(-1,[234, 356]), (-1,[235, 346]), (1,[236, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨5,0,2,3,8⟩
def clause : Clause := [[(-1,[25, 358]), (1,[35, 258]), (-1,[58, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨5,2,1,6,9⟩
def clause : Clause := [[(-1,[125, 569]), (-1,[256, 159]), (1,[259, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨5,2,6,7,8⟩
def clause : Clause := [[(1,[256, 578]), (-1,[257, 568]), (-1,[258, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (1,[14, 137]), (-1,[17, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 2 5 0 6 8 9
def clause : Clause := [[(-1,[68, 259]), (-1,[689, 25]), (-1,[89, 256]), (1,[69, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 2 5 3 4 1 7
def clause : Clause := [[(-1,[134, 257]), (-1,[147, 235]), (1,[137, 245]), (-1,[347, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 6 9 2 3 5 1
def clause : Clause := [[(-1,[235, 169]), (1,[135, 269]), (-1,[125, 369]), (-1,[123, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.supportPent (2,1,9,7,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 6 2 5 8 9
def clause : Clause := [[(1,[258, 369]), (-1,[589, 236]), (-1,[289, 356]), (-1,[259, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 4 7 2 3 5 1
def clause : Clause := [[(-1,[235, 147]), (1,[135, 247]), (-1,[125, 347]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 6 7 2 3 5 1
def clause : Clause := [[(-1,[235, 167]), (1,[135, 267]), (-1,[125, 367]), (-1,[123, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 6 7 2 4 5 8
def clause : Clause := [[(-1,[245, 678]), (-1,[458, 267]), (1,[258, 467]), (-1,[248, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    signed_clause hs C31.terms (by simpa [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C32.terms (by
      have h := p.upper_area.1
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C33.terms (by
      have h := p.upper_area.2
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 2 3 4 9 1 true (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,9) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,1,9,7,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [7, 48, 21], ⟨278, false, (65333/100000)⟩⟩, ⟨.polynomial 1, [70, 63, 68, 64, 15], ⟨18, true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [74, 49, 72, 57, 12], ⟨28, true, (52779/500000)⟩⟩, ⟨.polynomial 3, [46, 41, 45, 42, 8], ⟨136, true, (137151/1000000)⟩⟩, ⟨.polynomial 4, [57, 46, 56, 47, 15], ⟨146, true, (11961/100000)⟩⟩, ⟨.polynomial 5, [62, 32, 58, 46, 9], ⟨247, true, (164701/1000000)⟩⟩, ⟨.polynomial 6, [76, 27, 68, 54, 13], ⟨57, true, (94699/1000000)⟩⟩, ⟨.polynomial 7, [70, 26, 69, 31, 8], ⟨59, true, (107811/1000000)⟩⟩]
def state0 : List Endpoint := [⟨59, true, (107811/1000000)⟩, ⟨57, true, (94699/1000000)⟩, ⟨247, true, (164701/1000000)⟩, ⟨146, true, (11961/100000)⟩, ⟨136, true, (137151/1000000)⟩, ⟨28, true, (52779/500000)⟩, ⟨18, true, (106073/1000000)⟩, ⟨278, false, (65333/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [56, 44, 55, 45, 18], ⟨578, true, (120173/1000000)⟩⟩, ⟨.polynomial 9, [59, 28, 56, 33, 10], ⟨259, true, (40101/250000)⟩⟩, ⟨.polynomial 10, [7, 46, 72, 65, 17], ⟨38, true, (22397/200000)⟩⟩, ⟨.polynomial 11, [58, 28, 56, 2, 10], ⟨568, true, (23179/200000)⟩⟩, ⟨.polynomial 12, [61, 70, 34, 9, 2, 72, 25], ⟨269, true, (139429/1000000)⟩⟩, ⟨.polynomial 13, [51, 71, 35, 2, 48, 73, 26], ⟨369, true, (23713/250000)⟩⟩, ⟨.polynomial 14, [46, 4, 29, 70, 45, 62, 21], ⟨379, true, (115147/1000000)⟩⟩, ⟨.polynomial 15, [32, 80, 74, 53, 75, 52, 18], ⟨67, true, (128681/1000000)⟩⟩]
def state1 : List Endpoint := [⟨67, true, (128681/1000000)⟩, ⟨379, true, (115147/1000000)⟩, ⟨369, true, (23713/250000)⟩, ⟨269, true, (139429/1000000)⟩, ⟨568, true, (23179/200000)⟩, ⟨38, true, (22397/200000)⟩, ⟨259, true, (40101/250000)⟩, ⟨578, true, (120173/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [76, 51, 32, 81, 74, 54, 19], ⟨69, true, (79367/500000)⟩⟩, ⟨.polynomial 17, [73, 44, 54, 70, 65, 60, 19], ⟨237, true, (18223/100000)⟩⟩, ⟨.polynomial 18, [67, 45, 41, 71, 66, 13, 20], ⟨267, true, (132981/1000000)⟩⟩, ⟨.polynomial 19, [90, 7, 71, 81, 87, 47, 26], ⟨46, true, (109387/1000000)⟩⟩, ⟨.polynomial 20, [74, 36, 48, 7, 71, 42, 27], ⟨469, true, (4347/31250)⟩⟩, ⟨.polynomial 21, [14, 5, 44], ⟨56, true, (15819/50000)⟩⟩, ⟨.polynomial 22, [6, 82, 39], ⟨78, true, (314681/1000000)⟩⟩, ⟨.polynomial 23, [83, 6, 39], ⟨89, true, (172367/500000)⟩⟩]
def state2 : List Endpoint := [⟨89, true, (172367/500000)⟩, ⟨78, true, (314681/1000000)⟩, ⟨56, true, (15819/50000)⟩, ⟨469, true, (4347/31250)⟩, ⟨46, true, (109387/1000000)⟩, ⟨267, true, (132981/1000000)⟩, ⟨237, true, (18223/100000)⟩, ⟨69, true, (79367/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [6, 72, 61], ⟨235, true, (36823/100000)⟩⟩, ⟨.polynomial 25, [19, 73, 54], ⟨245, true, (350701/1000000)⟩⟩, ⟨.polynomial 26, [74, 7, 49], ⟨256, true, (318981/1000000)⟩⟩, ⟨.polynomial 27, [8, 72, 44], ⟨278, true, (318981/1000000)⟩⟩, ⟨.polynomial 28, [70, 14, 7], ⟨349, true, (81739/250000)⟩⟩, ⟨.polynomial 29, [67, 62, 17], ⟨358, true, (60379/200000)⟩⟩, ⟨.polynomial 30, [67, 15, 50], ⟨359, true, (301147/1000000)⟩⟩, ⟨.polynomial 31, [88], ⟨123, true, (279/1000)⟩⟩]
def state3 : List Endpoint := [⟨123, true, (279/1000)⟩, ⟨359, true, (301147/1000000)⟩, ⟨358, true, (60379/200000)⟩, ⟨349, true, (81739/250000)⟩, ⟨278, true, (318981/1000000)⟩, ⟨256, true, (318981/1000000)⟩, ⟨245, true, (350701/1000000)⟩, ⟨235, true, (36823/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [62], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 33, [77], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [47, 22, 94, 12, 106, 9, 89], ⟨236, true, (122203/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [48, 26, 12, 28, 107, 10, 90], ⟨237, true, (191813/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [46, 73, 84, 0, 33, 25, 49], ⟨78, false, (316559/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,8, true⟩, [47, 74, 85, 1, 92, 44], ⟨278, false, (155129/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,1, false⟩, [48, 75, 86, 2, 6, 4], ⟨137, false, (508443/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,8, true⟩, [49, 76, 87, 3, 86, 9], ⟨578, true, (123/1000)⟩⟩]
def state4 : List Endpoint := [⟨578, true, (123/1000)⟩, ⟨137, false, (508443/1000000)⟩, ⟨278, false, (155129/250000)⟩, ⟨78, false, (316559/500000)⟩, ⟨237, true, (191813/1000000)⟩, ⟨236, true, (122203/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (721/1000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨578, true, (123/1000)⟩, ⟨137, false, (508443/1000000)⟩, ⟨278, false, (155129/250000)⟩, ⟨78, false, (316559/500000)⟩, ⟨236, true, (122203/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨359, true, (301147/1000000)⟩, ⟨349, true, (81739/250000)⟩, ⟨278, true, (318981/1000000)⟩, ⟨256, true, (318981/1000000)⟩, ⟨245, true, (350701/1000000)⟩, ⟨235, true, (36823/100000)⟩, ⟨89, true, (172367/500000)⟩, ⟨56, true, (15819/50000)⟩, ⟨46, true, (109387/1000000)⟩, ⟨267, true, (132981/1000000)⟩, ⟨568, true, (23179/200000)⟩, ⟨59, true, (107811/1000000)⟩, ⟨146, true, (11961/100000)⟩, ⟨136, true, (137151/1000000)⟩, ⟨28, true, (52779/500000)⟩, ⟨18, true, (106073/1000000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (332981149811/605000000000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 20, 21, 28, 32, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 60, 62, 63, 64, 65, 66, 67, 68, 69, 72, 73, 74, 77, 78, 80, 81, 82, 83, 85, 86, 87, 88, 90, 91, 92, 93, 95, 97, 100, 101, 102, 103, 104, 106, 109, 110, 111, 112] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [30, 18, 59, 11, 75, 72, 23], ⟨16, true, (6123/62500)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,9, true⟩, [31, 19, 60, 12, 75, 20, 15], ⟨69, true, (19031/100000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,5, true⟩, [32, 2, 12, 64, 78, 73], ⟨57, true, (50221/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [5, 42, 62, 20, 15, 52, 51], ⟨456, true, (131623/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 5,8, true⟩, [6, 43, 63, 21, 65, 4], ⟨568, true, (7653/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [33, 1, 59, 62, 83, 82, 81], ⟨26, true, (114867/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [34, 2, 60, 63, 13, 72, 69], ⟨126, true, (71389/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,9, true⟩, [35, 3, 61, 64, 16, 15], ⟨369, true, (50743/500000)⟩⟩]
def state5 : List Endpoint := [⟨369, true, (50743/500000)⟩, ⟨126, true, (71389/250000)⟩, ⟨26, true, (114867/1000000)⟩, ⟨568, true, (7653/62500)⟩, ⟨456, true, (131623/1000000)⟩, ⟨57, true, (50221/500000)⟩, ⟨69, true, (19031/100000)⟩, ⟨16, true, (6123/62500)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [36, 4, 62, 65, 13, 34], ⟨156, false, (36313/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, false⟩, [15, 29, 30, 66, 42, 41, 72], ⟨256, false, (611477/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [36, 55, 57, 59, 87, 86, 85], ⟨27, true, (114867/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [37, 56, 58, 60, 27, 26, 10], ⟨67, true, (135103/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [38, 57, 59, 61, 80, 25, 19], ⟨237, true, (293417/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [39, 58, 60, 62, 78, 24, 6], ⟨267, true, (257/1600)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [38, 51, 55, 14, 86, 37, 84], ⟨17, true, (94717/1000000)⟩⟩, ⟨.polynomial 34, [22, 44], ⟨239, true, (97989/500000)⟩⟩]
def state6 : List Endpoint := [⟨239, true, (97989/500000)⟩, ⟨17, true, (94717/1000000)⟩, ⟨267, true, (257/1600)⟩, ⟨237, true, (293417/1000000)⟩, ⟨67, true, (135103/1000000)⟩, ⟨27, true, (114867/1000000)⟩, ⟨256, false, (611477/1000000)⟩, ⟨156, false, (36313/62500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 35, [4, 85, 55], ⟨78, true, (321103/1000000)⟩⟩, ⟨.polynomial 36, [86, 15, 55], ⟨89, true, (37631/100000)⟩⟩, ⟨.polynomial 37, [22, 83, 75], ⟨234, true, (308203/1000000)⟩⟩, ⟨.polynomial 38, [6, 81, 72], ⟨235, true, (479417/1000000)⟩⟩, ⟨.polynomial 39, [82, 6, 63], ⟨256, true, (2773/8000)⟩⟩, ⟨.polynomial 39, [11, 83, 64], ⟨267, false, (425477/1000000)⟩⟩, ⟨.polynomial 40, [8, 81, 61], ⟨278, true, (2773/8000)⟩⟩, ⟨.polynomial 41, [80, 77, 19], ⟨345, true, (317623/1000000)⟩⟩]
def state7 : List Endpoint := [⟨345, true, (317623/1000000)⟩, ⟨278, true, (2773/8000)⟩, ⟨267, false, (425477/1000000)⟩, ⟨256, true, (2773/8000)⟩, ⟨235, true, (479417/1000000)⟩, ⟨234, true, (308203/1000000)⟩, ⟨89, true, (37631/100000)⟩, ⟨78, true, (321103/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 42, [78, 75, 19], ⟨358, true, (9639/31250)⟩⟩, ⟨.polynomial 43, [76, 17, 63], ⟨389, true, (143743/500000)⟩⟩, ⟨.polynomial 44, [26, 67, 63], ⟨589, true, (309/1000)⟩⟩, ⟨.polynomial 45, [8, 81, 7, 84, 55], ⟨236, true, (6363/50000)⟩⟩, ⟨.polynomial 5, [9, 75, 94, 84, 34], ⟨247, true, (50997/250000)⟩⟩, ⟨.polynomial 46, [105, 4, 100, 9, 59], ⟨35, true, (455451/1000000)⟩⟩, ⟨.polynomial 7, [102, 3, 101, 74, 55], ⟨59, true, (22227/200000)⟩⟩, ⟨.polynomial 47, [94, 73, 10, 75, 22], ⟨259, true, (88059/500000)⟩⟩]
def state8 : List Endpoint := [⟨259, true, (88059/500000)⟩, ⟨59, true, (22227/200000)⟩, ⟨35, true, (455451/1000000)⟩, ⟨247, true, (50997/250000)⟩, ⟨236, true, (6363/50000)⟩, ⟨589, true, (309/1000)⟩, ⟨389, true, (143743/500000)⟩, ⟨358, true, (9639/31250)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 48, [94, 27, 93, 75, 22], ⟨578, true, (62087/500000)⟩⟩, ⟨.polynomial 49, [106, 80, 18, 91, 34], ⟨14, true, (48037/500000)⟩⟩, ⟨.polynomial 10, [56, 9, 105, 101, 64], ⟨38, true, (14461/125000)⟩⟩, ⟨.polynomial 11, [96, 74, 94, 2, 37], ⟨568, true, (1916/15625)⟩⟩, ⟨.polynomial 50, [106, 9, 18, 80, 71], ⟨189, true, (96567/1000000)⟩⟩, ⟨.polynomial 13, [91, 19, 79, 2, 45, 106, 73], ⟨369, true, (54353/500000)⟩⟩, ⟨.polynomial 51, [107, 6, 76, 114, 20, 17, 68], ⟨69, true, (48181/250000)⟩⟩, ⟨.polynomial 52, [97, 101, 86, 19, 95, 102, 71], ⟨137, true, (1117/5000)⟩⟩]
def state9 : List Endpoint := [⟨137, true, (1117/5000)⟩, ⟨69, true, (48181/250000)⟩, ⟨369, true, (54353/500000)⟩, ⟨189, true, (96567/1000000)⟩, ⟨568, true, (1916/15625)⟩, ⟨38, true, (14461/125000)⟩, ⟨14, true, (48037/500000)⟩, ⟨578, true, (62087/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨137, true, (1117/5000)⟩, ⟨69, true, (48181/250000)⟩, ⟨369, true, (54353/500000)⟩, ⟨189, true, (96567/1000000)⟩, ⟨568, true, (1916/15625)⟩, ⟨38, true, (14461/125000)⟩, ⟨14, true, (48037/500000)⟩, ⟨259, true, (88059/500000)⟩, ⟨59, true, (22227/200000)⟩, ⟨35, true, (455451/1000000)⟩, ⟨247, true, (50997/250000)⟩, ⟨236, true, (6363/50000)⟩, ⟨389, true, (143743/500000)⟩, ⟨345, true, (317623/1000000)⟩, ⟨278, true, (2773/8000)⟩, ⟨267, false, (425477/1000000)⟩, ⟨256, true, (2773/8000)⟩, ⟨235, true, (479417/1000000)⟩, ⟨78, true, (321103/1000000)⟩, ⟨239, true, (97989/500000)⟩, ⟨17, true, (94717/1000000)⟩, ⟨267, true, (257/1600)⟩, ⟨237, true, (293417/1000000)⟩, ⟨27, true, (114867/1000000)⟩, ⟨126, true, (71389/250000)⟩, ⟨26, true, (114867/1000000)⟩, ⟨57, true, (50221/500000)⟩, ⟨278, false, (155129/250000)⟩, ⟨78, false, (316559/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨245, true, (350701/1000000)⟩, ⟨28, true, (52779/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨15, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 29, 33, 34, 37, 42, 43, 45, 46, 47, 52, 62, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 114, 115, 116, 117, 118] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 14, [57, 7, 44, 17, 12, 69, 37], ⟨379, true, (71759/500000)⟩⟩, ⟨.polynomial 53, [7, 61, 55, 10, 21, 14, 30], ⟨47, true, (22573/200000)⟩⟩, ⟨.polynomial 15, [48, 11, 20, 63, 77, 62, 37], ⟨67, true, (70249/500000)⟩⟩, ⟨.polynomial 54, [20, 50, 73, 5, 34, 52, 32], ⟨269, true, (207677/1000000)⟩⟩, ⟨.polynomial 20, [36, 49, 59, 0, 75, 53, 41], ⟨469, true, (154611/1000000)⟩⟩, ⟨.polynomial 21, [31, 2, 55], ⟨56, true, (16697/50000)⟩⟩, ⟨.polynomial 22, [3, 81, 52], ⟨78, true, (163249/500000)⟩⟩, ⟨.polynomial 23, [82, 8, 52], ⟨89, true, (94681/250000)⟩⟩]
def state10 : List Endpoint := [⟨89, true, (94681/250000)⟩, ⟨78, true, (163249/500000)⟩, ⟨56, true, (16697/50000)⟩, ⟨469, true, (154611/1000000)⟩, ⟨269, true, (207677/1000000)⟩, ⟨67, true, (70249/500000)⟩, ⟨47, true, (22573/200000)⟩, ⟨379, true, (71759/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [19, 80, 72], ⟨234, true, (15663/50000)⟩⟩, ⟨.polynomial 25, [19, 78, 65], ⟨245, true, (97497/250000)⟩⟩, ⟨.polynomial 56, [76, 6, 55], ⟨289, true, (393677/1000000)⟩⟩, ⟨.polynomial 28, [75, 13, 6], ⟨349, true, (356317/1000000)⟩⟩, ⟨.polynomial 30, [72, 11, 60], ⟨359, true, (164759/500000)⟩⟩, ⟨.polynomial 57, [37, 28], ⟨127, true, (16679/100000)⟩⟩, ⟨.polynomial 31, [5], ⟨123, true, (15663/50000)⟩⟩, ⟨.polynomial 33, [28], ⟨135, false, (682377/1000000)⟩⟩]
def state11 : List Endpoint := [⟨135, false, (682377/1000000)⟩, ⟨123, true, (15663/50000)⟩, ⟨127, true, (16679/100000)⟩, ⟨359, true, (164759/500000)⟩, ⟨349, true, (356317/1000000)⟩, ⟨289, true, (393677/1000000)⟩, ⟨245, true, (97497/250000)⟩, ⟨234, true, (15663/50000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [59, 20, 91, 10, 99, 33, 90], ⟨236, true, (67/500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,5, false⟩, [60, 21, 92, 11, 98, 54], ⟨256, false, (610371/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,7, false⟩, [46, 64, 93, 15, 41, 45], ⟨267, false, (210673/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [60, 83, 91, 2, 5, 19, 73], ⟨167, true, (30443/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [60, 80, 89, 42, 53, 25, 63], ⟨78, false, (632661/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [59, 74, 87, 93, 44, 19, 14], ⟨67, true, (573/4000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,8, true⟩, [4, 72, 43, 91, 90, 26], ⟨578, true, (62213/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,9, true⟩, [60, 27, 89, 39, 102, 31, 15], ⟨69, true, (213007/1000000)⟩⟩]
def state12 : List Endpoint := [⟨69, true, (213007/1000000)⟩, ⟨578, true, (62213/500000)⟩, ⟨67, true, (573/4000)⟩, ⟨78, false, (632661/1000000)⟩, ⟨167, true, (30443/250000)⟩, ⟨267, false, (210673/500000)⟩, ⟨256, false, (610371/1000000)⟩, ⟨236, true, (67/500)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨69, true, (213007/1000000)⟩, ⟨578, true, (62213/500000)⟩, ⟨67, true, (573/4000)⟩, ⟨78, false, (632661/1000000)⟩, ⟨167, true, (30443/250000)⟩, ⟨267, false, (210673/500000)⟩, ⟨256, false, (610371/1000000)⟩, ⟨236, true, (67/500)⟩, ⟨135, false, (682377/1000000)⟩, ⟨123, true, (15663/50000)⟩, ⟨359, true, (164759/500000)⟩, ⟨349, true, (356317/1000000)⟩, ⟨289, true, (393677/1000000)⟩, ⟨245, true, (97497/250000)⟩, ⟨234, true, (15663/50000)⟩, ⟨137, true, (1117/5000)⟩, ⟨189, true, (96567/1000000)⟩, ⟨568, true, (1916/15625)⟩, ⟨259, true, (88059/500000)⟩, ⟨278, true, (2773/8000)⟩, ⟨256, true, (2773/8000)⟩, ⟨235, true, (479417/1000000)⟩, ⟨239, true, (97989/500000)⟩, ⟨267, true, (257/1600)⟩, ⟨26, true, (114867/1000000)⟩, ⟨278, false, (155129/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨28, true, (52779/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨15, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 24, 27, 28, 31, 38, 40, 41, 43, 45, 49, 51, 54, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 1,9, true⟩, [31, 17, 58, 20, 59, 43, 16], ⟨169, true, (94473/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,5, true⟩, [32, 2, 20, 62, 74, 70], ⟨57, true, (20143/200000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [27, 41, 60, 25, 15, 50, 49], ⟨456, true, (137511/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 5,8, true⟩, [28, 42, 61, 26, 63, 4], ⟨568, true, (122661/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [34, 1, 57, 60, 13, 69, 66], ⟨126, true, (11761/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,9, true⟩, [35, 2, 58, 61, 16, 15], ⟨369, true, (55407/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [14, 50, 21, 58, 81, 79, 78], ⟨27, true, (57577/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [36, 3, 57, 60, 29, 25, 19], ⟨269, true, (107751/500000)⟩⟩]
def state13 : List Endpoint := [⟨269, true, (107751/500000)⟩, ⟨27, true, (57577/500000)⟩, ⟨369, true, (55407/500000)⟩, ⟨126, true, (11761/40000)⟩, ⟨568, true, (122661/1000000)⟩, ⟨456, true, (137511/1000000)⟩, ⟨57, true, (20143/200000)⟩, ⟨169, true, (94473/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [36, 52, 54, 56, 22, 29, 17], ⟨237, true, (170053/500000)⟩⟩, ⟨.polynomial 35, [11, 76, 48], ⟨78, true, (1317/4000)⟩⟩, ⟨.polynomial 36, [77, 10, 48], ⟨89, true, (399007/1000000)⟩⟩, ⟨.polynomial 37, [18, 75, 67], ⟨234, true, (8/25)⟩⟩, ⟨.polynomial 38, [3, 73, 64], ⟨235, true, (263053/500000)⟩⟩, ⟨.polynomial 58, [71, 5, 51], ⟨289, true, (200751/500000)⟩⟩, ⟨.polynomial 41, [70, 67, 11], ⟨345, true, (323511/1000000)⟩⟩, ⟨.polynomial 42, [68, 65, 11], ⟨358, true, (308661/1000000)⟩⟩]
def state14 : List Endpoint := [⟨358, true, (308661/1000000)⟩, ⟨345, true, (323511/1000000)⟩, ⟨289, true, (200751/500000)⟩, ⟨235, true, (263053/500000)⟩, ⟨234, true, (8/25)⟩, ⟨89, true, (399007/1000000)⟩, ⟨78, true, (1317/4000)⟩, ⟨237, true, (170053/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 43, [66, 10, 54], ⟨389, true, (148407/500000)⟩⟩, ⟨.polynomial 44, [18, 57, 54], ⟨589, true, (155213/500000)⟩⟩, ⟨.polynomial 45, [6, 71, 5, 74, 48], ⟨236, true, (13671/100000)⟩⟩, ⟨.polynomial 46, [92, 3, 88, 6, 50], ⟨35, true, (494097/1000000)⟩⟩, ⟨.polynomial 59, [0, 63, 90, 30, 28], ⟨59, true, (112249/1000000)⟩⟩, ⟨.polynomial 60, [8, 64, 83, 31, 29], ⟨259, true, (96507/500000)⟩⟩, ⟨.polynomial 48, [83, 18, 82, 64, 28], ⟨578, true, (124431/1000000)⟩⟩, ⟨.polynomial 10, [50, 7, 92, 89, 54], ⟨38, true, (23143/200000)⟩⟩]
def state15 : List Endpoint := [⟨38, true, (23143/200000)⟩, ⟨578, true, (124431/1000000)⟩, ⟨259, true, (96507/500000)⟩, ⟨59, true, (112249/1000000)⟩, ⟨35, true, (494097/1000000)⟩, ⟨236, true, (13671/100000)⟩, ⟨589, true, (155213/500000)⟩, ⟨389, true, (148407/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 11, [84, 63, 82, 1, 49], ⟨568, true, (61331/500000)⟩⟩, ⟨.polynomial 50, [93, 7, 14, 68, 60], ⟨189, true, (99967/1000000)⟩⟩, ⟨.polynomial 52, [83, 87, 72, 13, 81, 88, 58], ⟨137, true, (229693/1000000)⟩⟩, ⟨.polynomial 14, [76, 5, 64, 14, 10, 88, 58], ⟨379, true, (155341/1000000)⟩⟩, ⟨.polynomial 15, [67, 8, 18, 81, 95, 80, 57], ⟨67, true, (148059/1000000)⟩⟩, ⟨.polynomial 61, [11, 10, 15, 82, 7, 79, 60], ⟨369, true, (29109/250000)⟩⟩, ⟨.polynomial 62, [17, 76, 92, 85, 39, 78, 38], ⟨247, true, (21711/100000)⟩⟩, ⟨.polynomial 19, [105, 6, 95, 100, 55, 78, 62], ⟨46, true, (22621/200000)⟩⟩]
def state16 : List Endpoint := [⟨46, true, (22621/200000)⟩, ⟨247, true, (21711/100000)⟩, ⟨369, true, (29109/250000)⟩, ⟨67, true, (148059/1000000)⟩, ⟨379, true, (155341/1000000)⟩, ⟨137, true, (229693/1000000)⟩, ⟨189, true, (99967/1000000)⟩, ⟨568, true, (61331/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨46, true, (22621/200000)⟩, ⟨247, true, (21711/100000)⟩, ⟨369, true, (29109/250000)⟩, ⟨67, true, (148059/1000000)⟩, ⟨379, true, (155341/1000000)⟩, ⟨137, true, (229693/1000000)⟩, ⟨189, true, (99967/1000000)⟩, ⟨568, true, (61331/500000)⟩, ⟨38, true, (23143/200000)⟩, ⟨59, true, (112249/1000000)⟩, ⟨236, true, (13671/100000)⟩, ⟨345, true, (323511/1000000)⟩, ⟨235, true, (263053/500000)⟩, ⟨89, true, (399007/1000000)⟩, ⟨237, true, (170053/500000)⟩, ⟨27, true, (57577/500000)⟩, ⟨126, true, (11761/40000)⟩, ⟨57, true, (20143/200000)⟩, ⟨169, true, (94473/1000000)⟩, ⟨78, false, (632661/1000000)⟩, ⟨167, true, (30443/250000)⟩, ⟨267, false, (210673/500000)⟩, ⟨135, false, (682377/1000000)⟩, ⟨123, true, (15663/50000)⟩, ⟨245, true, (97497/250000)⟩, ⟨278, false, (155129/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨28, true, (52779/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨15, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 17, 19, 21, 23, 25, 27, 30, 31, 35, 36, 37, 40, 41, 45, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 63, [12, 20, 61, 51, 23, 42, 22], ⟨267, true, (2669/15625)⟩⟩, ⟨.polynomial 64, [25, 40, 48, 0, 63, 43, 32], ⟨467, true, (23263/250000)⟩⟩, ⟨.polynomial 54, [14, 20, 63, 4, 25, 43, 24], ⟨269, true, (30473/125000)⟩⟩, ⟨.polynomial 65, [3, 69, 48], ⟨48, true, (59821/200000)⟩⟩, ⟨.polynomial 21, [21, 7, 46], ⟨56, true, (170887/500000)⟩⟩, ⟨.polynomial 22, [8, 71, 44], ⟨78, true, (334059/1000000)⟩⟩, ⟨.polynomial 55, [16, 69, 61], ⟨234, true, (32271/100000)⟩⟩, ⟨.polynomial 25, [8, 67, 55], ⟨245, true, (40311/100000)⟩⟩]
def state17 : List Endpoint := [⟨245, true, (40311/100000)⟩, ⟨234, true, (32271/100000)⟩, ⟨78, true, (334059/1000000)⟩, ⟨56, true, (170887/500000)⟩, ⟨48, true, (59821/200000)⟩, ⟨269, true, (30473/125000)⟩, ⟨467, true, (23263/250000)⟩, ⟨267, true, (2669/15625)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 26, [68, 7, 50], ⟨256, true, (22301/62500)⟩⟩, ⟨.polynomial 27, [8, 66, 48], ⟨278, true, (22301/62500)⟩⟩, ⟨.polynomial 56, [67, 7, 48], ⟨289, true, (53723/125000)⟩⟩, ⟨.polynomial 66, [66, 62, 9], ⟨347, true, (69763/250000)⟩⟩, ⟨.polynomial 30, [64, 16, 52], ⟨359, true, (341341/1000000)⟩⟩, ⟨.polynomial 67, [63, 15, 51], ⟨389, true, (75609/250000)⟩⟩, ⟨.polynomial 57, [30, 35], ⟨127, true, (43231/250000)⟩⟩, ⟨.polynomial 31, [8], ⟨123, true, (32271/100000)⟩⟩]
def state18 : List Endpoint := [⟨123, true, (32271/100000)⟩, ⟨127, true, (43231/250000)⟩, ⟨389, true, (75609/250000)⟩, ⟨359, true, (341341/1000000)⟩, ⟨347, true, (69763/250000)⟩, ⟨289, true, (53723/125000)⟩, ⟨278, true, (22301/62500)⟩, ⟨256, true, (22301/62500)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 33, [27], ⟨135, false, (676489/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [53, 24, 83, 12, 90, 29, 82], ⟨236, true, (69477/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,5, false⟩, [54, 25, 84, 13, 90, 49], ⟨256, false, (610327/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,7, false⟩, [38, 58, 85, 22, 34, 44], ⟨267, false, (10529/25000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [54, 75, 83, 2, 5, 25, 66], ⟨167, true, (123523/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [54, 73, 81, 35, 48, 29, 57], ⟨78, false, (316329/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,8, true⟩, [3, 64, 21, 82, 81, 29], ⟨578, true, (3111/25000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,9, true⟩, [54, 30, 80, 14, 93, 32, 36], ⟨69, true, (112611/500000)⟩⟩]
def state19 : List Endpoint := [⟨69, true, (112611/500000)⟩, ⟨578, true, (3111/25000)⟩, ⟨78, false, (316329/500000)⟩, ⟨167, true, (123523/1000000)⟩, ⟨267, false, (10529/25000)⟩, ⟨256, false, (610327/1000000)⟩, ⟨236, true, (69477/500000)⟩, ⟨135, false, (676489/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 1,9, true⟩, [55, 31, 81, 15, 82, 67, 30], ⟨169, true, (95961/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,5, true⟩, [56, 2, 15, 85, 97, 93], ⟨57, true, (50359/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [51, 65, 83, 25, 18, 74, 73], ⟨456, true, (139477/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 5,8, true⟩, [52, 66, 84, 26, 86, 4], ⟨568, true, (122663/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [58, 1, 81, 83, 12, 92, 89], ⟨126, true, (296527/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 73, 34, 81, 102, 101, 100], ⟨27, true, (14497/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [58, 74, 76, 78, 23, 42, 14], ⟨237, true, (355573/1000000)⟩⟩, ⟨.polynomial 36, [97, 7, 69], ⟨89, true, (205611/500000)⟩⟩]
def state20 : List Endpoint := [⟨89, true, (205611/500000)⟩, ⟨237, true, (355573/1000000)⟩, ⟨27, true, (14497/125000)⟩, ⟨126, true, (296527/1000000)⟩, ⟨568, true, (122663/1000000)⟩, ⟨456, true, (139477/1000000)⟩, ⟨57, true, (50359/500000)⟩, ⟨169, true, (95961/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨89, true, (205611/500000)⟩, ⟨237, true, (355573/1000000)⟩, ⟨27, true, (14497/125000)⟩, ⟨126, true, (296527/1000000)⟩, ⟨568, true, (122663/1000000)⟩, ⟨456, true, (139477/1000000)⟩, ⟨57, true, (50359/500000)⟩, ⟨169, true, (95961/1000000)⟩, ⟨578, true, (3111/25000)⟩, ⟨78, false, (316329/500000)⟩, ⟨167, true, (123523/1000000)⟩, ⟨267, false, (10529/25000)⟩, ⟨236, true, (69477/500000)⟩, ⟨135, false, (676489/1000000)⟩, ⟨123, true, (32271/100000)⟩, ⟨389, true, (75609/250000)⟩, ⟨359, true, (341341/1000000)⟩, ⟨347, true, (69763/250000)⟩, ⟨289, true, (53723/125000)⟩, ⟨245, true, (40311/100000)⟩, ⟨78, true, (334059/1000000)⟩, ⟨48, true, (59821/200000)⟩, ⟨278, false, (155129/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨28, true, (52779/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨15, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 21, 24, 26, 28, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 37, [12, 60, 52], ⟨234, true, (162477/500000)⟩⟩, ⟨.polynomial 38, [2, 58, 50], ⟨235, true, (541573/1000000)⟩⟩, ⟨.polynomial 41, [54, 52, 7], ⟨345, true, (325477/1000000)⟩⟩, ⟨.polynomial 42, [53, 50, 7], ⟨358, true, (308663/1000000)⟩⟩, ⟨.polynomial 44, [12, 41, 38], ⟨589, true, (7761/25000)⟩⟩, ⟨.polynomial 45, [4, 55, 3, 57, 32], ⟨236, true, (140009/1000000)⟩⟩, ⟨.polynomial 46, [75, 2, 71, 4, 34], ⟨35, true, (253443/500000)⟩⟩, ⟨.polynomial 59, [0, 47, 73, 23, 20], ⟨59, true, (116609/1000000)⟩⟩]
def state21 : List Endpoint := [⟨59, true, (116609/1000000)⟩, ⟨35, true, (253443/500000)⟩, ⟨236, true, (140009/1000000)⟩, ⟨589, true, (7761/25000)⟩, ⟨358, true, (308663/1000000)⟩, ⟨345, true, (325477/1000000)⟩, ⟨235, true, (541573/1000000)⟩, ⟨234, true, (162477/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 60, [6, 48, 66, 24, 21], ⟨259, true, (201211/1000000)⟩⟩, ⟨.polynomial 50, [73, 4, 9, 49, 41], ⟨189, true, (10169/100000)⟩⟩, ⟨.polynomial 52, [63, 67, 53, 8, 27, 68, 39], ⟨137, true, (231797/1000000)⟩⟩, ⟨.polynomial 14, [57, 2, 45, 9, 26, 68, 39], ⟨379, true, (80201/500000)⟩⟩, ⟨.polynomial 15, [48, 5, 32, 62, 75, 61, 38], ⟨67, true, (75451/500000)⟩⟩, ⟨.polynomial 61, [8, 7, 31, 63, 4, 60, 41], ⟨369, true, (1217/10000)⟩⟩, ⟨.polynomial 62, [12, 57, 72, 31, 28, 59, 27], ⟨247, true, (55611/250000)⟩⟩, ⟨.polynomial 63, [13, 25, 73, 63, 29, 54, 28], ⟨267, true, (44447/250000)⟩⟩]
def state22 : List Endpoint := [⟨267, true, (44447/250000)⟩, ⟨247, true, (55611/250000)⟩, ⟨369, true, (1217/10000)⟩, ⟨67, true, (75451/500000)⟩, ⟨379, true, (80201/500000)⟩, ⟨137, true, (231797/1000000)⟩, ⟨189, true, (10169/100000)⟩, ⟨259, true, (201211/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 64, [35, 52, 60, 0, 75, 55, 44], ⟨467, true, (95279/1000000)⟩⟩, ⟨.polynomial 54, [15, 24, 75, 3, 31, 55, 30], ⟨269, true, (25511/100000)⟩⟩, ⟨.polynomial 21, [24, 5, 57], ⟨56, true, (17231/50000)⟩⟩, ⟨.polynomial 22, [6, 82, 55], ⟨78, true, (168451/500000)⟩⟩, ⟨.polynomial 55, [14, 80, 72], ⟨234, true, (326009/1000000)⟩⟩, ⟨.polynomial 25, [6, 78, 66], ⟨245, true, (102111/250000)⟩⟩, ⟨.polynomial 26, [79, 6, 61], ⟨256, true, (90947/250000)⟩⟩, ⟨.polynomial 56, [77, 5, 58], ⟨289, true, (44111/100000)⟩⟩]
def state23 : List Endpoint := [⟨289, true, (44111/100000)⟩, ⟨256, true, (90947/250000)⟩, ⟨245, true, (102111/250000)⟩, ⟨234, true, (326009/1000000)⟩, ⟨78, true, (168451/500000)⟩, ⟨56, true, (17231/50000)⟩, ⟨269, true, (25511/100000)⟩, ⟨467, true, (95279/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 66, [76, 72, 7], ⟨347, true, (281279/1000000)⟩⟩, ⟨.polynomial 30, [74, 13, 62], ⟨359, true, (173201/500000)⟩⟩, ⟨.polynomial 67, [73, 12, 61], ⟨389, true, (3077/10000)⟩⟩, ⟨.polynomial 57, [30, 38], ⟨127, true, (174449/1000000)⟩⟩, ⟨.polynomial 31, [7], ⟨123, true, (326009/1000000)⟩⟩, ⟨.polynomial 33, [26], ⟨135, false, (674523/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [63, 34, 93, 11, 100, 28, 92], ⟨236, true, (28119/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,5, false⟩, [64, 35, 94, 12, 100, 59], ⟨256, false, (305163/500000)⟩⟩]
def state24 : List Endpoint := [⟨256, false, (305163/500000)⟩, ⟨236, true, (28119/200000)⟩, ⟨135, false, (674523/1000000)⟩, ⟨123, true, (326009/1000000)⟩, ⟨127, true, (174449/1000000)⟩, ⟨389, true, (3077/10000)⟩, ⟨359, true, (173201/500000)⟩, ⟨347, true, (281279/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,7, false⟩, [41, 68, 95, 19, 34, 54], ⟨267, false, (210519/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [64, 85, 93, 2, 5, 22, 76], ⟨167, true, (24807/200000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,8, true⟩, [2, 73, 18, 91, 90, 38], ⟨578, true, (124441/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,9, true⟩, [63, 39, 89, 12, 102, 27, 35], ⟨69, true, (233541/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 1,9, true⟩, [64, 40, 90, 13, 91, 76, 26], ⟨169, true, (48383/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [59, 73, 91, 21, 15, 82, 81], ⟨456, true, (140277/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 5,8, true⟩, [60, 74, 92, 22, 94, 3], ⟨568, true, (15333/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [66, 1, 89, 91, 10, 100, 97], ⟨126, true, (29743/100000)⟩⟩]
def state25 : List Endpoint := [⟨126, true, (29743/100000)⟩, ⟨568, true, (15333/125000)⟩, ⟨456, true, (140277/1000000)⟩, ⟨169, true, (48383/500000)⟩, ⟨69, true, (233541/1000000)⟩, ⟨578, true, (124441/1000000)⟩, ⟨167, true, (24807/200000)⟩, ⟨267, false, (210519/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨126, true, (29743/100000)⟩, ⟨568, true, (15333/125000)⟩, ⟨456, true, (140277/1000000)⟩, ⟨169, true, (48383/500000)⟩, ⟨69, true, (233541/1000000)⟩, ⟨578, true, (124441/1000000)⟩, ⟨167, true, (24807/200000)⟩, ⟨267, false, (210519/500000)⟩, ⟨236, true, (28119/200000)⟩, ⟨135, false, (674523/1000000)⟩, ⟨123, true, (326009/1000000)⟩, ⟨389, true, (3077/10000)⟩, ⟨359, true, (173201/500000)⟩, ⟨347, true, (281279/1000000)⟩, ⟨289, true, (44111/100000)⟩, ⟨245, true, (102111/250000)⟩, ⟨234, true, (326009/1000000)⟩, ⟨78, true, (168451/500000)⟩, ⟨137, true, (231797/1000000)⟩, ⟨235, true, (541573/1000000)⟩, ⟨57, true, (50359/500000)⟩, ⟨78, false, (316329/500000)⟩, ⟨48, true, (59821/200000)⟩, ⟨278, false, (155129/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨28, true, (52779/500000)⟩, ⟨145, false, (31657/55000)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨15, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 29, 38, 46, 49, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [9, 42, 18, 50, 71, 70, 69], ⟨27, true, (58127/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [27, 43, 45, 47, 17, 20, 11], ⟨237, true, (180419/500000)⟩⟩, ⟨.polynomial 36, [66, 6, 38], ⟨89, true, (419541/1000000)⟩⟩, ⟨.polynomial 37, [11, 64, 56], ⟨234, true, (65319/200000)⟩⟩, ⟨.polynomial 38, [2, 62, 54], ⟨235, true, (273419/500000)⟩⟩, ⟨.polynomial 41, [58, 56, 7], ⟨345, true, (326277/1000000)⟩⟩, ⟨.polynomial 42, [57, 54, 7], ⟨358, true, (38583/125000)⟩⟩, ⟨.polynomial 44, [12, 45, 42], ⟨589, true, (310441/1000000)⟩⟩]
def state26 : List Endpoint := [⟨589, true, (310441/1000000)⟩, ⟨358, true, (38583/125000)⟩, ⟨345, true, (326277/1000000)⟩, ⟨235, true, (273419/500000)⟩, ⟨234, true, (65319/200000)⟩, ⟨89, true, (419541/1000000)⟩, ⟨237, true, (180419/500000)⟩, ⟨27, true, (58127/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 45, [4, 59, 3, 61, 36], ⟨236, true, (1129/8000)⟩⟩, ⟨.polynomial 46, [79, 2, 75, 4, 38], ⟨35, true, (511239/1000000)⟩⟩, ⟨.polynomial 59, [0, 51, 77, 22, 19], ⟨59, true, (118247/1000000)⟩⟩, ⟨.polynomial 60, [6, 52, 70, 23, 20], ⟨259, true, (25551/125000)⟩⟩, ⟨.polynomial 10, [37, 5, 78, 75, 41], ⟨38, true, (28929/250000)⟩⟩, ⟨.polynomial 50, [78, 5, 10, 54, 46], ⟨189, true, (51431/500000)⟩⟩, ⟨.polynomial 52, [68, 72, 58, 9, 27, 73, 44], ⟨137, true, (233317/1000000)⟩⟩, ⟨.polynomial 14, [62, 3, 50, 10, 26, 73, 44], ⟨379, true, (20329/125000)⟩⟩]
def state27 : List Endpoint := [⟨379, true, (20329/125000)⟩, ⟨137, true, (233317/1000000)⟩, ⟨189, true, (51431/500000)⟩, ⟨38, true, (28929/250000)⟩, ⟨259, true, (25551/125000)⟩, ⟨59, true, (118247/1000000)⟩, ⟨35, true, (511239/1000000)⟩, ⟨236, true, (1129/8000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 15, [53, 6, 33, 67, 80, 66, 43], ⟨67, true, (30413/200000)⟩⟩, ⟨.polynomial 61, [9, 8, 31, 68, 5, 65, 46], ⟨369, true, (61861/500000)⟩⟩, ⟨.polynomial 62, [13, 62, 77, 31, 28, 64, 27], ⟨247, true, (225103/1000000)⟩⟩, ⟨.polynomial 63, [14, 25, 78, 68, 29, 59, 28], ⟨267, true, (9007/50000)⟩⟩, ⟨.polynomial 64, [35, 57, 65, 0, 80, 60, 49], ⟨467, true, (9613/100000)⟩⟩, ⟨.polynomial 54, [16, 24, 80, 3, 31, 60, 30], ⟨269, true, (259373/1000000)⟩⟩, ⟨.polynomial 21, [42, 5, 62], ⟨56, true, (345783/1000000)⟩⟩, ⟨.polynomial 22, [6, 87, 60], ⟨78, true, (67613/200000)⟩⟩]
def state28 : List Endpoint := [⟨78, true, (67613/200000)⟩, ⟨56, true, (345783/1000000)⟩, ⟨269, true, (259373/1000000)⟩, ⟨467, true, (9613/100000)⟩, ⟨267, true, (9007/50000)⟩, ⟨247, true, (225103/1000000)⟩, ⟨369, true, (61861/500000)⟩, ⟨67, true, (30413/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 55, [15, 85, 77], ⟨234, true, (2617/8000)⟩⟩, ⟨.polynomial 25, [6, 83, 71], ⟨245, true, (411103/1000000)⟩⟩, ⟨.polynomial 26, [84, 6, 66], ⟨256, true, (18307/50000)⟩⟩, ⟨.polynomial 56, [82, 5, 63], ⟨289, true, (445373/1000000)⟩⟩, ⟨.polynomial 66, [81, 77, 7], ⟨347, true, (28213/100000)⟩⟩, ⟨.polynomial 30, [79, 13, 67], ⟨359, true, (43579/125000)⟩⟩, ⟨.polynomial 67, [78, 12, 66], ⟨389, true, (154861/500000)⟩⟩, ⟨.polynomial 57, [31, 38], ⟨127, true, (21877/125000)⟩⟩]
def state29 : List Endpoint := [⟨127, true, (21877/125000)⟩, ⟨389, true, (154861/500000)⟩, ⟨359, true, (43579/125000)⟩, ⟨347, true, (28213/100000)⟩, ⟨289, true, (445373/1000000)⟩, ⟨256, true, (18307/50000)⟩, ⟨245, true, (411103/1000000)⟩, ⟨234, true, (2617/8000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 31, [7], ⟨123, true, (2617/8000)⟩⟩, ⟨.polynomial 33, [27], ⟨135, false, (673723/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [68, 35, 98, 11, 105, 29, 97], ⟨236, true, (70577/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,7, false⟩, [56, 72, 99, 18, 34, 58], ⟨267, false, (420997/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [68, 89, 97, 1, 4, 21, 80], ⟨167, true, (124329/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [68, 87, 95, 35, 62, 24, 71], ⟨78, false, (632657/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,9, true⟩, [67, 39, 93, 11, 106, 27, 35], ⟨69, true, (59561/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 1,9, true⟩, [68, 40, 94, 12, 95, 80, 25], ⟨169, true, (48651/500000)⟩⟩]
def state30 : List Endpoint := [⟨169, true, (48651/500000)⟩, ⟨69, true, (59561/250000)⟩, ⟨78, false, (632657/1000000)⟩, ⟨167, true, (124329/1000000)⟩, ⟨267, false, (420997/1000000)⟩, ⟨236, true, (70577/500000)⟩, ⟨135, false, (673723/1000000)⟩, ⟨123, true, (2617/8000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨169, true, (48651/500000)⟩, ⟨69, true, (59561/250000)⟩, ⟨78, false, (632657/1000000)⟩, ⟨167, true, (124329/1000000)⟩, ⟨267, false, (420997/1000000)⟩, ⟨135, false, (673723/1000000)⟩, ⟨123, true, (2617/8000)⟩, ⟨389, true, (154861/500000)⟩, ⟨359, true, (43579/125000)⟩, ⟨347, true, (28213/100000)⟩, ⟨289, true, (445373/1000000)⟩, ⟨245, true, (411103/1000000)⟩, ⟨234, true, (2617/8000)⟩, ⟨78, true, (67613/200000)⟩, ⟨267, true, (9007/50000)⟩, ⟨137, true, (233317/1000000)⟩, ⟨589, true, (310441/1000000)⟩, ⟨358, true, (38583/125000)⟩, ⟨235, true, (273419/500000)⟩, ⟨568, true, (15333/125000)⟩, ⟨57, true, (50359/500000)⟩, ⟨48, true, (59821/200000)⟩, ⟨278, false, (155129/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨15, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 14, 15, 16, 20, 25, 32, 33, 35, 41, 60, 62, 63, 64, 66, 67, 68, 69, 70, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [22, 33, 51, 14, 11, 42, 41], ⟨456, true, (5627/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,3, false⟩, [27, 0, 48, 50, 13, 19], ⟨236, true, (141211/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [28, 1, 49, 51, 8, 60, 57], ⟨126, true, (59551/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [8, 41, 18, 49, 70, 69, 68], ⟨27, true, (58217/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [28, 42, 44, 46, 16, 22, 10], ⟨237, true, (2901/8000)⟩⟩, ⟨.polynomial 36, [65, 6, 37], ⟨89, true, (106061/250000)⟩⟩, ⟨.polynomial 37, [4, 63, 55], ⟨234, true, (327211/1000000)⟩⟩, ⟨.polynomial 38, [2, 61, 53], ⟨235, true, (4389/8000)⟩⟩]
def state31 : List Endpoint := [⟨235, true, (4389/8000)⟩, ⟨234, true, (327211/1000000)⟩, ⟨89, true, (106061/250000)⟩, ⟨237, true, (2901/8000)⟩, ⟨27, true, (58217/500000)⟩, ⟨126, true, (59551/200000)⟩, ⟨236, true, (141211/1000000)⟩, ⟨456, true, (5627/40000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 41, [57, 55, 7], ⟨345, true, (13067/40000)⟩⟩, ⟨.polynomial 45, [2, 56, 1, 58, 35], ⟨236, true, (141513/1000000)⟩⟩, ⟨.polynomial 46, [76, 27, 72, 2, 37], ⟨35, true, (512717/1000000)⟩⟩, ⟨.polynomial 59, [0, 48, 74, 19, 16], ⟨59, true, (118899/1000000)⟩⟩, ⟨.polynomial 60, [4, 49, 67, 20, 17], ⟨259, true, (205729/1000000)⟩⟩, ⟨.polynomial 50, [74, 29, 7, 50, 43], ⟨189, true, (4141/40000)⟩⟩, ⟨.polynomial 52, [64, 68, 54, 6, 23, 69, 42], ⟨137, true, (58467/250000)⟩⟩, ⟨.polynomial 14, [58, 2, 46, 7, 22, 69, 42], ⟨379, true, (163493/1000000)⟩⟩]
def state32 : List Endpoint := [⟨379, true, (163493/1000000)⟩, ⟨137, true, (58467/250000)⟩, ⟨189, true, (4141/40000)⟩, ⟨259, true, (205729/1000000)⟩, ⟨59, true, (118899/1000000)⟩, ⟨35, true, (512717/1000000)⟩, ⟨236, true, (141513/1000000)⟩, ⟨345, true, (13067/40000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 15, [49, 5, 29, 63, 76, 62, 41], ⟨67, true, (38123/250000)⟩⟩, ⟨.polynomial 61, [33, 7, 27, 64, 4, 61, 44], ⟨369, true, (31121/250000)⟩⟩, ⟨.polynomial 62, [10, 58, 73, 27, 24, 60, 23], ⟨247, true, (28261/125000)⟩⟩, ⟨.polynomial 63, [11, 22, 74, 64, 25, 55, 24], ⟨267, true, (181077/1000000)⟩⟩, ⟨.polynomial 64, [31, 53, 61, 0, 76, 56, 47], ⟨467, true, (96529/1000000)⟩⟩, ⟨.polynomial 54, [13, 21, 76, 3, 27, 56, 26], ⟨269, true, (816/3125)⟩⟩, ⟨.polynomial 22, [5, 82, 55], ⟨78, true, (84623/250000)⟩⟩, ⟨.polynomial 55, [13, 80, 72], ⟨234, true, (327513/1000000)⟩⟩]
def state33 : List Endpoint := [⟨234, true, (327513/1000000)⟩, ⟨78, true, (84623/250000)⟩, ⟨269, true, (816/3125)⟩, ⟨467, true, (96529/1000000)⟩, ⟨267, true, (181077/1000000)⟩, ⟨247, true, (28261/125000)⟩, ⟨369, true, (31121/250000)⟩, ⟨67, true, (38123/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 25, [5, 78, 66], ⟨245, true, (51511/125000)⟩⟩, ⟨.polynomial 26, [79, 5, 61], ⟨256, true, (367077/1000000)⟩⟩, ⟨.polynomial 56, [77, 4, 58], ⟨289, true, (5589/12500)⟩⟩, ⟨.polynomial 66, [76, 72, 6], ⟨347, true, (282529/1000000)⟩⟩, ⟨.polynomial 30, [74, 12, 62], ⟨359, true, (349493/1000000)⟩⟩, ⟨.polynomial 67, [73, 11, 61], ⟨389, true, (77621/250000)⟩⟩, ⟨.polynomial 57, [27, 34], ⟨127, true, (175219/1000000)⟩⟩, ⟨.polynomial 31, [7], ⟨123, true, (327513/1000000)⟩⟩]
def state34 : List Endpoint := [⟨123, true, (327513/1000000)⟩, ⟨127, true, (175219/1000000)⟩, ⟨389, true, (77621/250000)⟩, ⟨359, true, (349493/1000000)⟩, ⟨347, true, (282529/1000000)⟩, ⟨289, true, (5589/12500)⟩, ⟨256, true, (367077/1000000)⟩, ⟨245, true, (51511/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 33, [23], ⟨135, false, (26933/40000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,7, false⟩, [35, 66, 93, 16, 29, 55], ⟨267, false, (42097/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [63, 83, 91, 24, 3, 19, 74], ⟨167, true, (24887/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,9, true⟩, [62, 54, 86, 9, 99, 23, 29], ⟨69, true, (240737/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 1,9, true⟩, [63, 55, 87, 10, 88, 73, 22], ⟨169, true, (97603/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [59, 70, 88, 17, 12, 79, 78], ⟨456, true, (140823/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,3, false⟩, [64, 0, 85, 87, 14, 30], ⟨236, true, (70781/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [65, 1, 86, 88, 7, 97, 94], ⟨126, true, (297869/1000000)⟩⟩]
def state35 : List Endpoint := [⟨126, true, (297869/1000000)⟩, ⟨236, true, (70781/500000)⟩, ⟨456, true, (140823/1000000)⟩, ⟨169, true, (97603/1000000)⟩, ⟨69, true, (240737/1000000)⟩, ⟨167, true, (24887/200000)⟩, ⟨267, false, (42097/100000)⟩, ⟨135, false, (26933/40000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨126, true, (297869/1000000)⟩, ⟨236, true, (70781/500000)⟩, ⟨456, true, (140823/1000000)⟩, ⟨169, true, (97603/1000000)⟩, ⟨69, true, (240737/1000000)⟩, ⟨167, true, (24887/200000)⟩, ⟨267, false, (42097/100000)⟩, ⟨135, false, (26933/40000)⟩, ⟨123, true, (327513/1000000)⟩, ⟨389, true, (77621/250000)⟩, ⟨359, true, (349493/1000000)⟩, ⟨347, true, (282529/1000000)⟩, ⟨289, true, (5589/12500)⟩, ⟨245, true, (51511/125000)⟩, ⟨234, true, (327513/1000000)⟩, ⟨78, true, (84623/250000)⟩, ⟨137, true, (58467/250000)⟩, ⟨235, true, (4389/8000)⟩, ⟨78, false, (632657/1000000)⟩, ⟨589, true, (310441/1000000)⟩, ⟨358, true, (38583/125000)⟩, ⟨568, true, (15333/125000)⟩, ⟨57, true, (50359/500000)⟩, ⟨48, true, (59821/200000)⟩, ⟨278, false, (155129/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨15, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 25, 32, 42, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [7, 40, 16, 48, 69, 68, 67], ⟨27, true, (14563/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [27, 41, 43, 45, 15, 18, 9], ⟨237, true, (363239/1000000)⟩⟩, ⟨.polynomial 36, [64, 6, 36], ⟨89, true, (426737/1000000)⟩⟩, ⟨.polynomial 37, [4, 62, 54], ⟨234, true, (163781/500000)⟩⟩, ⟨.polynomial 38, [2, 60, 52], ⟨235, true, (549239/1000000)⟩⟩, ⟨.polynomial 41, [56, 54, 7], ⟨345, true, (326823/1000000)⟩⟩, ⟨.polynomial 45, [2, 55, 1, 57, 34], ⟨236, true, (141669/1000000)⟩⟩, ⟨.polynomial 46, [75, 27, 71, 2, 36], ⟨35, true, (20529/40000)⟩⟩]
def state36 : List Endpoint := [⟨35, true, (20529/40000)⟩, ⟨236, true, (141669/1000000)⟩, ⟨345, true, (326823/1000000)⟩, ⟨235, true, (549239/1000000)⟩, ⟨234, true, (163781/500000)⟩, ⟨89, true, (426737/1000000)⟩, ⟨237, true, (363239/1000000)⟩, ⟨27, true, (14563/125000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 59, [0, 47, 73, 18, 15], ⟨59, true, (119159/1000000)⟩⟩, ⟨.polynomial 60, [4, 48, 66, 19, 16], ⟨259, true, (206257/1000000)⟩⟩, ⟨.polynomial 50, [73, 29, 7, 49, 42], ⟨189, true, (25969/250000)⟩⟩, ⟨.polynomial 52, [63, 67, 53, 6, 22, 68, 41], ⟨137, true, (14631/62500)⟩⟩, ⟨.polynomial 14, [57, 2, 45, 7, 21, 68, 41], ⟨379, true, (163821/1000000)⟩⟩, ⟨.polynomial 15, [48, 5, 28, 62, 75, 61, 40], ⟨67, true, (152643/1000000)⟩⟩, ⟨.polynomial 61, [33, 7, 26, 63, 4, 60, 43], ⟨369, true, (62397/500000)⟩⟩, ⟨.polynomial 62, [10, 57, 72, 26, 23, 59, 22], ⟨247, true, (226509/1000000)⟩⟩]
def state37 : List Endpoint := [⟨247, true, (226509/1000000)⟩, ⟨369, true, (62397/500000)⟩, ⟨67, true, (152643/1000000)⟩, ⟨379, true, (163821/1000000)⟩, ⟨137, true, (14631/62500)⟩, ⟨189, true, (25969/250000)⟩, ⟨259, true, (206257/1000000)⟩, ⟨59, true, (119159/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 63, [11, 21, 73, 63, 24, 54, 23], ⟨267, true, (181437/1000000)⟩⟩, ⟨.polynomial 64, [30, 52, 60, 0, 75, 55, 46], ⟨467, true, (48339/500000)⟩⟩, ⟨.polynomial 54, [13, 21, 75, 3, 26, 55, 25], ⟨269, true, (52377/200000)⟩⟩, ⟨.polynomial 22, [5, 81, 54], ⟨78, true, (338643/1000000)⟩⟩, ⟨.polynomial 55, [13, 79, 71], ⟨234, true, (327669/1000000)⟩⟩, ⟨.polynomial 25, [5, 77, 65], ⟨245, true, (412509/1000000)⟩⟩, ⟨.polynomial 26, [78, 5, 60], ⟨256, true, (367437/1000000)⟩⟩, ⟨.polynomial 56, [76, 4, 57], ⟨289, true, (89577/200000)⟩⟩]
def state38 : List Endpoint := [⟨289, true, (89577/200000)⟩, ⟨256, true, (367437/1000000)⟩, ⟨245, true, (412509/1000000)⟩, ⟨234, true, (327669/1000000)⟩, ⟨78, true, (338643/1000000)⟩, ⟨269, true, (52377/200000)⟩, ⟨467, true, (48339/500000)⟩, ⟨267, true, (181437/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 66, [75, 71, 6], ⟨347, true, (141339/500000)⟩⟩, ⟨.polynomial 30, [73, 12, 61], ⟨359, true, (349821/1000000)⟩⟩, ⟨.polynomial 67, [72, 11, 60], ⟨389, true, (155397/500000)⟩⟩, ⟨.polynomial 57, [27, 33], ⟨127, true, (87647/500000)⟩⟩, ⟨.polynomial 31, [7], ⟨123, true, (327669/1000000)⟩⟩, ⟨.polynomial 33, [23], ⟨135, false, (673177/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,7, false⟩, [48, 65, 92, 16, 29, 54], ⟨267, false, (2631/6250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [62, 82, 90, 24, 3, 19, 73], ⟨167, true, (62239/500000)⟩⟩]
def state39 : List Endpoint := [⟨167, true, (62239/500000)⟩, ⟨267, false, (2631/6250)⟩, ⟨135, false, (673177/1000000)⟩, ⟨123, true, (327669/1000000)⟩, ⟨127, true, (87647/500000)⟩, ⟨389, true, (155397/500000)⟩, ⟨359, true, (349821/1000000)⟩, ⟨347, true, (141339/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨167, true, (62239/500000)⟩, ⟨267, false, (2631/6250)⟩, ⟨135, false, (673177/1000000)⟩, ⟨123, true, (327669/1000000)⟩, ⟨389, true, (155397/500000)⟩, ⟨359, true, (349821/1000000)⟩, ⟨347, true, (141339/500000)⟩, ⟨289, true, (89577/200000)⟩, ⟨256, true, (367437/1000000)⟩, ⟨245, true, (412509/1000000)⟩, ⟨234, true, (327669/1000000)⟩, ⟨78, true, (338643/1000000)⟩, ⟨267, true, (181437/1000000)⟩, ⟨137, true, (14631/62500)⟩, ⟨189, true, (25969/250000)⟩, ⟨59, true, (119159/1000000)⟩, ⟨235, true, (549239/1000000)⟩, ⟨89, true, (426737/1000000)⟩, ⟨78, false, (632657/1000000)⟩, ⟨589, true, (310441/1000000)⟩, ⟨358, true, (38583/125000)⟩, ⟨568, true, (15333/125000)⟩, ⟨57, true, (50359/500000)⟩, ⟨48, true, (59821/200000)⟩, ⟨278, false, (155129/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 15, 20, 21, 23, 27, 29, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 0,9, true⟩, [29, 21, 53, 8, 65, 15, 17], ⟨69, true, (121/500)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 1,9, true⟩, [30, 22, 54, 9, 55, 40, 15], ⟨169, true, (97761/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [26, 37, 55, 14, 11, 46, 45], ⟨456, true, (70443/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,3, false⟩, [31, 0, 52, 54, 13, 19], ⟨236, true, (70843/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [32, 1, 53, 55, 7, 64, 61], ⟨126, true, (74479/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [7, 45, 18, 53, 73, 72, 71], ⟨27, true, (29133/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [32, 46, 48, 50, 16, 22, 9], ⟨237, true, (363469/1000000)⟩⟩, ⟨.polynomial 36, [69, 6, 41], ⟨89, true, (107/250)⟩⟩]
def state40 : List Endpoint := [⟨89, true, (107/250)⟩, ⟨237, true, (363469/1000000)⟩, ⟨27, true, (29133/250000)⟩, ⟨126, true, (74479/250000)⟩, ⟨236, true, (70843/500000)⟩, ⟨456, true, (70443/500000)⟩, ⟨169, true, (97761/1000000)⟩, ⟨69, true, (121/500)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 37, [4, 67, 59], ⟨234, true, (163843/500000)⟩⟩, ⟨.polynomial 38, [2, 65, 57], ⟨235, true, (549469/1000000)⟩⟩, ⟨.polynomial 41, [61, 59, 7], ⟨345, true, (163443/500000)⟩⟩, ⟨.polynomial 45, [2, 60, 1, 62, 39], ⟨236, true, (70863/500000)⟩⟩, ⟨.polynomial 46, [79, 32, 76, 2, 41], ⟨35, true, (102683/200000)⟩⟩, ⟨.polynomial 60, [3, 52, 70, 18, 15], ⟨259, true, (206457/1000000)⟩⟩, ⟨.polynomial 50, [77, 33, 6, 53, 46], ⟨189, true, (52027/500000)⟩⟩, ⟨.polynomial 52, [67, 71, 57, 5, 21, 72, 45], ⟨137, true, (234181/1000000)⟩⟩]
def state41 : List Endpoint := [⟨137, true, (234181/1000000)⟩, ⟨189, true, (52027/500000)⟩, ⟨259, true, (206457/1000000)⟩, ⟨35, true, (102683/200000)⟩, ⟨236, true, (70863/500000)⟩, ⟨345, true, (163443/500000)⟩, ⟨235, true, (549469/1000000)⟩, ⟨234, true, (163843/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 14, [61, 2, 49, 6, 20, 72, 45], ⟨379, true, (163947/1000000)⟩⟩, ⟨.polynomial 15, [52, 4, 28, 66, 79, 65, 44], ⟨67, true, (76349/500000)⟩⟩, ⟨.polynomial 61, [37, 6, 25, 67, 4, 64, 47], ⟨369, true, (62461/500000)⟩⟩, ⟨.polynomial 62, [9, 61, 76, 25, 22, 63, 21], ⟨247, true, (56667/250000)⟩⟩, ⟨.polynomial 63, [10, 20, 77, 67, 23, 58, 22], ⟨267, true, (22697/125000)⟩⟩, ⟨.polynomial 64, [30, 56, 64, 0, 79, 59, 50], ⟨467, true, (4837/50000)⟩⟩, ⟨.polynomial 54, [12, 20, 79, 3, 25, 59, 24], ⟨269, true, (262217/1000000)⟩⟩, ⟨.polynomial 55, [11, 82, 74], ⟨234, true, (163863/500000)⟩⟩]
def state42 : List Endpoint := [⟨234, true, (163863/500000)⟩, ⟨269, true, (262217/1000000)⟩, ⟨467, true, (4837/50000)⟩, ⟨267, true, (22697/125000)⟩, ⟨247, true, (56667/250000)⟩, ⟨369, true, (62461/500000)⟩, ⟨67, true, (76349/500000)⟩, ⟨379, true, (163947/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 25, [4, 80, 68], ⟨245, true, (103167/250000)⟩⟩, ⟨.polynomial 26, [81, 4, 63], ⟨256, true, (45947/125000)⟩⟩, ⟨.polynomial 56, [79, 3, 60], ⟨289, true, (448217/1000000)⟩⟩, ⟨.polynomial 66, [78, 74, 5], ⟨347, true, (14137/50000)⟩⟩, ⟨.polynomial 30, [76, 11, 64], ⟨359, true, (349947/1000000)⟩⟩, ⟨.polynomial 67, [75, 10, 63], ⟨389, true, (155461/500000)⟩⟩, ⟨.polynomial 57, [25, 31], ⟨127, true, (43831/250000)⟩⟩, ⟨.polynomial 31, [7], ⟨123, true, (163863/500000)⟩⟩]
def state43 : List Endpoint := [⟨123, true, (163863/500000)⟩, ⟨127, true, (43831/250000)⟩, ⟨389, true, (155461/500000)⟩, ⟨359, true, (349947/1000000)⟩, ⟨347, true, (14137/50000)⟩, ⟨289, true, (448217/1000000)⟩, ⟨256, true, (45947/125000)⟩, ⟨245, true, (103167/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨123, true, (163863/500000)⟩, ⟨127, true, (43831/250000)⟩, ⟨389, true, (155461/500000)⟩, ⟨359, true, (349947/1000000)⟩, ⟨347, true, (14137/50000)⟩, ⟨289, true, (448217/1000000)⟩, ⟨256, true, (45947/125000)⟩, ⟨245, true, (103167/250000)⟩, ⟨234, true, (163863/500000)⟩, ⟨267, true, (22697/125000)⟩, ⟨67, true, (76349/500000)⟩, ⟨137, true, (234181/1000000)⟩, ⟨189, true, (52027/500000)⟩, ⟨236, true, (70863/500000)⟩, ⟨345, true, (163443/500000)⟩, ⟨235, true, (549469/1000000)⟩, ⟨27, true, (29133/250000)⟩, ⟨78, false, (632657/1000000)⟩, ⟨589, true, (310441/1000000)⟩, ⟨358, true, (38583/125000)⟩, ⟨568, true, (15333/125000)⟩, ⟨57, true, (50359/500000)⟩, ⟨48, true, (59821/200000)⟩, ⟨278, false, (155129/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 14, 16, 17, 20, 21, 22, 26, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 100] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 33, [14], ⟨135, false, (336557/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,7, false⟩, [18, 33, 60, 11, 17, 24], ⟨267, false, (105239/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [31, 50, 58, 15, 3, 13, 41], ⟨167, true, (62247/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 1,9, true⟩, [30, 23, 53, 9, 54, 39, 15], ⟨169, true, (1223/12500)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [27, 36, 54, 13, 11, 45, 44], ⟨456, true, (14091/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,3, false⟩, [31, 0, 51, 53, 13, 20], ⟨236, true, (141733/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [32, 1, 52, 54, 6, 63, 60], ⟨126, true, (297933/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [32, 44, 46, 48, 15, 22, 7], ⟨237, true, (181777/500000)⟩⟩]
def state44 : List Endpoint := [⟨237, true, (181777/500000)⟩, ⟨126, true, (297933/1000000)⟩, ⟨236, true, (141733/1000000)⟩, ⟨456, true, (14091/100000)⟩, ⟨169, true, (1223/12500)⟩, ⟨167, true, (62247/500000)⟩, ⟨267, false, (105239/250000)⟩, ⟨135, false, (336557/500000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 37, [2, 64, 56], ⟨234, true, (327733/1000000)⟩⟩, ⟨.polynomial 38, [1, 62, 54], ⟨235, true, (274777/500000)⟩⟩, ⟨.polynomial 41, [58, 56, 5], ⟨345, true, (32691/100000)⟩⟩, ⟨.polynomial 45, [2, 57, 1, 59, 37], ⟨236, true, (35437/250000)⟩⟩, ⟨.polynomial 60, [2, 48, 66, 15, 11], ⟨259, true, (41307/200000)⟩⟩, ⟨.polynomial 52, [62, 66, 52, 3, 17, 67, 41], ⟨137, true, (46843/200000)⟩⟩, ⟨.polynomial 14, [56, 1, 44, 4, 16, 67, 41], ⟨379, true, (163997/1000000)⟩⟩, ⟨.polynomial 61, [33, 3, 20, 61, 2, 58, 42], ⟨369, true, (7811/62500)⟩⟩]
def state45 : List Endpoint := [⟨369, true, (7811/62500)⟩, ⟨379, true, (163997/1000000)⟩, ⟨137, true, (46843/200000)⟩, ⟨259, true, (41307/200000)⟩, ⟨236, true, (35437/250000)⟩, ⟨345, true, (32691/100000)⟩, ⟨235, true, (274777/500000)⟩, ⟨234, true, (327733/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 62, [6, 55, 70, 20, 16, 57, 15], ⟨247, true, (56683/250000)⟩⟩, ⟨.polynomial 63, [7, 14, 71, 61, 17, 52, 16], ⟨267, true, (18163/100000)⟩⟩, ⟨.polynomial 64, [25, 50, 58, 0, 73, 53, 45], ⟨467, true, (96763/1000000)⟩⟩, ⟨.polynomial 54, [9, 15, 73, 3, 19, 53, 18], ⟨269, true, (262363/1000000)⟩⟩, ⟨.polynomial 55, [8, 76, 68], ⟨234, true, (81937/250000)⟩⟩, ⟨.polynomial 25, [4, 74, 62], ⟨245, true, (103183/250000)⟩⟩, ⟨.polynomial 56, [72, 2, 53], ⟨289, true, (448363/1000000)⟩⟩, ⟨.polynomial 66, [71, 67, 4], ⟨347, true, (282763/1000000)⟩⟩]
def state46 : List Endpoint := [⟨347, true, (282763/1000000)⟩, ⟨289, true, (448363/1000000)⟩, ⟨245, true, (103183/250000)⟩, ⟨234, true, (81937/250000)⟩, ⟨269, true, (262363/1000000)⟩, ⟨467, true, (96763/1000000)⟩, ⟨267, true, (18163/100000)⟩, ⟨247, true, (56683/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨347, true, (282763/1000000)⟩, ⟨289, true, (448363/1000000)⟩, ⟨245, true, (103183/250000)⟩, ⟨234, true, (81937/250000)⟩, ⟨267, true, (18163/100000)⟩, ⟨369, true, (7811/62500)⟩, ⟨379, true, (163997/1000000)⟩, ⟨137, true, (46843/200000)⟩, ⟨236, true, (35437/250000)⟩, ⟨345, true, (32691/100000)⟩, ⟨235, true, (274777/500000)⟩, ⟨126, true, (297933/1000000)⟩, ⟨267, false, (105239/250000)⟩, ⟨589, true, (310441/1000000)⟩, ⟨358, true, (38583/125000)⟩, ⟨57, true, (50359/500000)⟩, ⟨48, true, (59821/200000)⟩, ⟨278, false, (155129/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨234, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 6, 8, 9, 10, 12, 13, 14, 17, 22, 42, 43, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 30, [38, 6, 26], ⟨359, true, (349997/1000000)⟩⟩, ⟨.polynomial 67, [37, 6, 25], ⟨389, true, (4859/15625)⟩⟩, ⟨.polynomial 57, [13, 14], ⟨127, true, (21917/125000)⟩⟩, ⟨.polynomial 31, [6], ⟨123, true, (81937/250000)⟩⟩, ⟨.polynomial 33, [13], ⟨135, false, (67309/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [27, 46, 52, 13, 2, 12, 37], ⟨167, true, (249/2000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [23, 31, 48, 10, 8, 40, 39], ⟨456, true, (140919/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,3, false⟩, [27, 0, 46, 48, 10, 17], ⟨236, true, (567/4000)⟩⟩]
def state47 : List Endpoint := [⟨236, true, (567/4000)⟩, ⟨456, true, (140919/1000000)⟩, ⟨167, true, (249/2000)⟩, ⟨135, false, (67309/100000)⟩, ⟨123, true, (81937/250000)⟩, ⟨127, true, (21917/125000)⟩, ⟨389, true, (4859/15625)⟩, ⟨359, true, (349997/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [27, 38, 40, 42, 11, 18, 4], ⟨237, true, (181793/500000)⟩⟩, ⟨.polynomial 37, [1, 56, 50], ⟨234, true, (1311/4000)⟩⟩, ⟨.polynomial 38, [1, 54, 48], ⟨235, true, (274793/500000)⟩⟩, ⟨.polynomial 41, [52, 50, 4], ⟨345, true, (326919/1000000)⟩⟩, ⟨.polynomial 45, [2, 51, 1, 53, 32], ⟨236, true, (35439/250000)⟩⟩, ⟨.polynomial 60, [2, 42, 58, 12, 8], ⟨259, true, (41313/200000)⟩⟩, ⟨.polynomial 14, [49, 0, 37, 3, 12, 58, 35], ⟨379, true, (10251/62500)⟩⟩, ⟨.polynomial 61, [28, 2, 16, 54, 1, 51, 36], ⟨369, true, (62499/500000)⟩⟩]
def state48 : List Endpoint := [⟨369, true, (62499/500000)⟩, ⟨379, true, (10251/62500)⟩, ⟨259, true, (41313/200000)⟩, ⟨236, true, (35439/250000)⟩, ⟨345, true, (326919/1000000)⟩, ⟨235, true, (274793/500000)⟩, ⟨234, true, (1311/4000)⟩, ⟨237, true, (181793/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 62, [5, 48, 61, 16, 12, 50, 11], ⟨247, true, (56689/250000)⟩⟩, ⟨.polynomial 63, [6, 11, 62, 54, 13, 45, 12], ⟨267, true, (3633/20000)⟩⟩, ⟨.polynomial 64, [20, 43, 51, 0, 64, 46, 39], ⟨467, true, (96773/1000000)⟩⟩, ⟨.polynomial 55, [6, 66, 60], ⟨234, true, (81939/250000)⟩⟩, ⟨.polynomial 25, [3, 64, 54], ⟨245, true, (103189/250000)⟩⟩, ⟨.polynomial 66, [62, 58, 2], ⟨347, true, (282773/1000000)⟩⟩, ⟨.polynomial 30, [60, 7, 48], ⟨359, true, (5469/15625)⟩⟩, ⟨.polynomial 31, [3], ⟨123, true, (81939/250000)⟩⟩]
def state49 : List Endpoint := [⟨123, true, (81939/250000)⟩, ⟨359, true, (5469/15625)⟩, ⟨347, true, (282773/1000000)⟩, ⟨245, true, (103189/250000)⟩, ⟨234, true, (81939/250000)⟩, ⟨467, true, (96773/1000000)⟩, ⟨267, true, (3633/20000)⟩, ⟨247, true, (56689/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨123, true, (81939/250000)⟩, ⟨359, true, (5469/15625)⟩, ⟨347, true, (282773/1000000)⟩, ⟨245, true, (103189/250000)⟩, ⟨234, true, (81939/250000)⟩, ⟨267, true, (3633/20000)⟩, ⟨369, true, (62499/500000)⟩, ⟨345, true, (326919/1000000)⟩, ⟨235, true, (274793/500000)⟩, ⟨358, true, (38583/125000)⟩, ⟨57, true, (50359/500000)⟩, ⟨48, true, (59821/200000)⟩, ⟨278, false, (155129/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨345, false, (31657/55000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 6, 8, 12, 13, 38, 39, 40, 41, 42, 44, 49, 50, 51, 53, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [12, 15, 29, 5, 3, 22, 21], ⟨456, true, (140923/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,3, false⟩, [15, 0, 27, 29, 5, 9], ⟨236, true, (141757/1000000)⟩⟩]
def state50 : List Endpoint := [⟨236, true, (141757/1000000)⟩, ⟨456, true, (140923/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-81939/250000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[1]), ((-274793/500000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-81939/250000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-279/1000),[])]
def factor4 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-347/500),[])]
def factor5 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-38583/125000),[])]
def factor6 : Polynomial := [((673081/1000000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor7 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-5469/15625),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-141757/1000000),[])]
def factor11 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-279/1000),[])]
def factor13 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-279/1000),[])]
def factor14 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-282773/1000000),[])]
def factor15 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-3633/20000),[])]
def factor16 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-62499/500000),[])]
def factor17 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-50359/500000),[])]
def factor19 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[5]),(-1,[3])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]),(-1,[3])]
def factor29 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation30
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation30
def factor30 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (3,4,5,7) [6] false
end CoordinateRelation31
def factor31 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[2, 3]), (1,[4, 9]), (-1,[2, 9]), (-1,[8])]
namespace CoordinateRelation32
def rel : Relation := Relation.quad (3,4,5,9) [6, 7] false
end CoordinateRelation32
def factor32 : Polynomial := [((32/125),[]), (-1,[3, 4]), (1,[2, 3]), (1,[4, 13]), (-1,[2, 13]), (-1,[12])]
namespace CoordinateRelation33
def rel : Relation := Relation.quad (3,8,5,7) [6] false
end CoordinateRelation33
def factor33 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (-1,[4, 11]), (1,[2, 11]), (1,[10]), ((-449/1000),[])]
namespace CoordinateRelation34
def rel : Relation := Relation.quad (3,8,5,9) [6, 7] false
end CoordinateRelation34
def factor34 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (1,[4, 13]), (-1,[2, 13]), (-1,[12]), ((-93/125),[])]
namespace CoordinateRelation35
def rel : Relation := Relation.quad (3,8,7,9) [6] false
end CoordinateRelation35
def factor35 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), ((-449/1000),[])]
namespace CoordinateRelation36
def rel : Relation := Relation.quad (4,5,9,6) [7] false
end CoordinateRelation36
def factor36 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (-1,[6, 13]), (1,[3, 6]), (1,[7, 12]), (-1,[7])]
namespace CoordinateRelation37
def rel : Relation := Relation.quad (4,5,9,8) [7] false
end CoordinateRelation37
def factor37 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (-1,[10, 13]), (1,[3, 10]), (1,[11, 12]), (-1,[11])]
namespace CoordinateRelation38
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation38
def factor38 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor39 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor41 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-59821/200000),[])]
def factor42 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor43 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor44 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor45 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor46 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor47 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor48 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor49 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor50 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-93/1000),[])]
namespace CoordinateRelation51
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation51
def factor51 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48, factor49, factor50, factor51]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state50, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨234, true, (81939/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((81939/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (274793/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((274793/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (81939/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((81939/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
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
  · have he := hb (⟨358, true, (38583/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((38583/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (326919/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((326919/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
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
  · have he := hb (⟨359, true, (5469/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((5469/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (141757/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((141757/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (282773/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((282773/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (3633/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((3633/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (62499/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((62499/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (50359/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((50359/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,4,5,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation31.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation31.rel.index facts true).getD [] = (CoordinateRelation31.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation31.rel.terms) hs (by decide +kernel) hr
    unfold factor31
    norm_num [CoordinateRelation31.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,4,5,9) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation32.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation32.rel.index facts true).getD [] = (CoordinateRelation32.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.rel.terms) hs (by decide +kernel) hr
    unfold factor32
    norm_num [CoordinateRelation32.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,5,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation33.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation33.rel.index facts true).getD [] = (CoordinateRelation33.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation33.rel.terms) hs (by decide +kernel) hr
    unfold factor33
    norm_num [CoordinateRelation33.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,5,9) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation34.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation34.rel.index facts true).getD [] = (CoordinateRelation34.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.rel.terms) hs (by decide +kernel) hr
    unfold factor34
    norm_num [CoordinateRelation34.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,7,9) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation35.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation35.rel.index facts true).getD [] = (CoordinateRelation35.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation35.rel.terms) hs (by decide +kernel) hr
    unfold factor35
    norm_num [CoordinateRelation35.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,9,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation36.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation36.rel.index facts true).getD [] = (CoordinateRelation36.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation36.rel.terms) hs (by decide +kernel) hr
    unfold factor36
    norm_num [CoordinateRelation36.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,9,8) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation37.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation37.rel.index facts true).getD [] = (CoordinateRelation37.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation37.rel.terms) hs (by decide +kernel) hr
    unfold factor37
    norm_num [CoordinateRelation37.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation38.terms (by simpa [CoordinateRelation38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation38.terms) hs (by decide +kernel) hr
    unfold factor38
    norm_num [CoordinateRelation38.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (59821/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((59821/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor47
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor48
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor49
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨368, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
    rw [← hsg] at he
    unfold factor50
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation51.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation51.rel.index facts true).getD [] = (CoordinateRelation51.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation51.rel.terms) hs (by decide +kernel) hr
    unfold factor51
    norm_num [CoordinateRelation51.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((18259/125000),(411807/1000000)), ((27883/200000),(118631/500000)), ((684331/1000000),(771413/1000000)), ((560537/1000000),(126489/200000)), ((136419/250000),(126489/200000)), ((560537/1000000),(100153/125000)), ((179979/250000),(12186/15625)), ((64843/250000),(193111/500000)), ((483809/1000000),(535487/1000000)), ((159669/250000),(79283/100000)), ((474161/500000),1), ((18259/125000),(84921/250000)), ((27883/200000),(58307/250000)), ((778587/1000000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(144657/500000)), ((673091/1000000),(220/251)), ((441819/1000000),(220/251)), ((23343/55000),(220/251)), ((435273/1000000),(220/251)), ((58251/250000),(220/251)), ((143347/1000000),(164073/250000)), ((7419/50000),(24643/31250)), ((258709/500000),(220/251)), ((10962/15625),1), ((31/251),(553493/1000000)), ((31/251),(516207/1000000)), ((611627/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,false,(100511/200000)⟩, ⟨0,2,true,(99489/200000)⟩, ⟨0,3,true,(435273/1000000)⟩, ⟨1,1,false,(326909/1000000)⟩, ⟨1,2,true,(673091/1000000)⟩, ⟨2,5,true,(435273/1000000)⟩, ⟨3,3,true,(441819/1000000)⟩, ⟨4,1,false,(144657/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(144657/500000)), ((673091/1000000),(220/251)), ((441819/1000000),(859773/1000000)), ((23343/55000),(16827/25000)), ((435273/1000000),(830779/1000000)), ((58251/250000),(220/251)), ((188259/1000000),(164073/250000)), ((7419/50000),(24643/31250)), ((258709/500000),(220/251)), ((85467/100000),1), ((31/251),(553493/1000000)), ((31/251),(80413/200000)), ((677067/1000000),1)]
def cutGroup1 : List Cut := [⟨4,10,true,(85467/100000)⟩, ⟨5,4,false,(820817/1000000)⟩, ⟨6,4,false,(16827/25000)⟩, ⟨7,3,false,(859773/1000000)⟩, ⟨8,12,false,(80413/200000)⟩, ⟨9,5,false,(830779/1000000)⟩, ⟨9,13,true,(677067/1000000)⟩, ⟨10,7,true,(188259/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(31657/55000)), ((31/251),(144657/500000)), ((673091/1000000),(220/251)), ((441819/1000000),(859773/1000000)), ((23343/55000),(16827/25000)), ((435273/1000000),(830779/1000000)), ((362389/1000000),(109211/125000)), ((188259/1000000),(610213/1000000)), ((163821/1000000),(170401/250000)), ((132311/250000),(220/251)), ((85467/100000),1), ((31/251),(553493/1000000)), ((31/251),(80413/200000)), ((677067/1000000),1)]
def cutGroup2 : List Cut := [⟨11,6,false,(109211/125000)⟩, ⟨12,7,false,(610213/1000000)⟩, ⟨13,8,false,(734091/1000000)⟩, ⟨14,8,false,(170401/250000)⟩, ⟨15,6,true,(168047/500000)⟩, ⟨16,6,true,(362389/1000000)⟩, ⟨17,9,true,(132311/250000)⟩, ⟨18,8,true,(163821/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(31657/55000)), ((31/251),(144657/500000)), ((673091/1000000),(86851/100000)), ((441819/1000000),(830779/1000000)), ((23343/55000),(16827/25000)), ((441819/1000000),(830779/1000000)), ((614347/1000000),(109211/125000)), ((43301/200000),(610213/1000000)), ((375761/1000000),(675839/1000000)), ((132311/250000),(220/251)), ((85467/100000),1), ((31/251),(553493/1000000)), ((31/251),(80413/200000)), ((677067/1000000),1)]
def cutGroup3 : List Cut := [⟨19,7,true,(43301/200000)⟩, ⟨20,6,true,(452389/1000000)⟩, ⟨21,8,true,(375761/1000000)⟩, ⟨22,6,true,(614347/1000000)⟩, ⟨23,8,false,(675839/1000000)⟩, ⟨24,3,false,(830779/1000000)⟩, ⟨24,5,true,(441819/1000000)⟩, ⟨25,2,false,(86851/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(447317/1000000)), ((13149/100000),(144657/500000)), ((673091/1000000),(86851/100000)), ((441819/1000000),(16827/25000)), ((441819/1000000),(16827/25000)), ((111239/250000),(830779/1000000)), ((614347/1000000),(109211/125000)), ((43301/200000),(610213/1000000)), ((375761/1000000),(675839/1000000)), ((132311/250000),(220/251)), ((85467/100000),1), ((31/251),(546297/1000000)), ((13149/100000),(80413/200000)), ((677067/1000000),1)]
def cutGroup4 : List Cut := [⟨25,11,false,(546297/1000000)⟩, ⟨26,12,true,(13149/100000)⟩, ⟨27,0,false,(509329/1000000)⟩, ⟨27,1,true,(13149/100000)⟩, ⟨27,5,true,(111239/250000)⟩, ⟨28,3,false,(16827/25000)⟩, ⟨28,4,true,(441819/1000000)⟩, ⟨29,0,false,(447317/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(447317/1000000)), ((13149/100000),(144657/500000)), ((673091/1000000),(86851/100000)), ((21427/40000),(16827/25000)), ((441819/1000000),(16827/25000)), ((111239/250000),(830779/1000000)), ((614347/1000000),(109211/125000)), ((43301/200000),(514423/1000000)), ((375761/1000000),(558277/1000000)), ((66783/125000),(220/251)), ((875491/1000000),1), ((31/251),(241047/500000)), ((13149/100000),(32/125)), ((677067/1000000),1)]
def cutGroup5 : List Cut := [⟨30,3,true,(21427/40000)⟩, ⟨31,8,false,(306187/500000)⟩, ⟨32,12,false,(32/125)⟩, ⟨33,8,false,(558277/1000000)⟩, ⟨34,10,true,(875491/1000000)⟩, ⟨35,9,true,(66783/125000)⟩, ⟨36,7,false,(514423/1000000)⟩, ⟨37,11,false,(241047/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((126183/1000000),(447317/1000000)), ((13199/100000),(144657/500000)), ((85197/125000),(86851/100000)), ((21427/40000),(16827/25000)), ((441819/1000000),(16827/25000)), ((21427/40000),(830779/1000000)), ((614347/1000000),(109211/125000)), ((43301/200000),(514423/1000000)), ((375761/1000000),(558277/1000000)), ((66783/125000),(220/251)), ((875491/1000000),1), ((126269/1000000),(43957/125000)), ((13199/100000),(32/125)), ((677067/1000000),1)]
def cutGroup6 : List Cut := [⟨38,5,true,(21427/40000)⟩, ⟨39,0,true,(126183/1000000)⟩, ⟨40,1,true,(13199/100000)⟩, ⟨41,11,false,(14959/40000)⟩, ⟨42,12,true,(13199/100000)⟩, ⟨43,11,true,(126269/1000000)⟩, ⟨1,2,true,(85197/125000)⟩, ⟨3,11,false,(43957/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((126183/1000000),(447317/1000000)), ((13199/100000),(71593/250000)), ((85197/125000),(51667/62500)), ((21427/40000),(16827/25000)), ((441819/1000000),(133791/200000)), ((21427/40000),(165361/200000)), ((614347/1000000),(109211/125000)), ((43301/200000),(514423/1000000)), ((375761/1000000),(558277/1000000)), ((66783/125000),(220/251)), ((113241/125000),1), ((126269/1000000),(43957/125000)), ((13199/100000),(32/125)), ((95789/125000),1)]
def cutGroup7 : List Cut := [⟨4,1,false,(71593/250000)⟩, ⟨44,2,false,(829923/1000000)⟩, ⟨44,10,true,(439741/500000)⟩, ⟨5,2,false,(51667/62500)⟩, ⟨5,10,true,(113241/125000)⟩, ⟨6,4,false,(133791/200000)⟩, ⟨9,5,false,(165361/200000)⟩, ⟨9,13,true,(95789/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((126183/1000000),(447317/1000000)), ((13199/100000),(71593/250000)), ((85197/125000),(51667/62500)), ((21427/40000),(16827/25000)), ((441819/1000000),(165533/250000)), ((21427/40000),(165361/200000)), ((614347/1000000),(820973/1000000)), ((43847/200000),(106779/250000)), ((375761/1000000),(558277/1000000)), ((25147/40000),(165361/200000)), ((113241/125000),1), ((126269/1000000),(43957/125000)), ((13199/100000),(32/125)), ((95789/125000),1)]
def cutGroup8 : List Cut := [⟨11,6,false,(829923/1000000)⟩, ⟨45,6,false,(820973/1000000)⟩, ⟨13,9,true,(538459/1000000)⟩, ⟨46,9,false,(165361/200000)⟩, ⟨17,9,true,(25147/40000)⟩, ⟨19,7,true,(43847/200000)⟩, ⟨20,7,false,(106779/250000)⟩, ⟨21,4,false,(165533/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((66937/500000),(447317/1000000)), ((26929/200000),(71593/250000)), ((85197/125000),(51667/62500)), ((21427/40000),(165533/250000)), ((441819/1000000),(165533/250000)), ((21427/40000),(12884/15625)), ((672171/1000000),(820973/1000000)), ((43847/200000),(106779/250000)), ((419771/1000000),(558277/1000000)), ((25147/40000),(165361/200000)), ((113241/125000),1), ((66937/500000),(43957/125000)), ((26929/200000),(32/125)), ((95789/125000),1)]
def cutGroup9 : List Cut := [⟨21,8,true,(419771/1000000)⟩, ⟨22,6,true,(672171/1000000)⟩, ⟨47,0,true,(66937/500000)⟩, ⟨48,11,true,(66937/500000)⟩, ⟨49,5,false,(12884/15625)⟩, ⟨26,12,true,(26929/200000)⟩, ⟨27,1,true,(26929/200000)⟩, ⟨28,3,false,(165533/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((134387/1000000),(438179/1000000)), ((26929/200000),(71593/250000)), ((85197/125000),(51667/62500)), ((136419/250000),(165533/250000)), ((21427/40000),(165533/250000)), ((136419/250000),(12884/15625)), ((672171/1000000),(820973/1000000)), ((43847/200000),(106779/250000)), ((419771/1000000),(272807/500000)), ((25147/40000),(165361/200000)), ((113241/125000),1), ((66937/500000),(43957/125000)), ((26929/200000),(123969/500000)), ((95789/125000),1)]
def cutGroup10 : List Cut := [⟨28,4,true,(21427/40000)⟩, ⟨29,0,false,(438179/1000000)⟩, ⟨30,3,true,(136419/250000)⟩, ⟨32,12,false,(10159/40000)⟩, ⟨33,8,false,(272807/500000)⟩, ⟨34,12,false,(123969/500000)⟩, ⟨38,5,true,(136419/250000)⟩, ⟨39,0,true,(134387/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((134387/1000000),(438179/1000000)), ((26949/200000),(270337/1000000)), ((684331/1000000),(205943/250000)), ((136419/250000),(165533/250000)), ((21427/40000),(165533/250000)), ((136419/250000),(12884/15625)), ((672171/1000000),(820973/1000000)), ((43847/200000),(106779/250000)), ((419771/1000000),(272807/500000)), ((25147/40000),(165361/200000)), ((113241/125000),1), ((134407/1000000),(84921/250000)), ((26949/200000),(123969/500000)), ((95789/125000),1)]
def cutGroup11 : List Cut := [⟨40,1,true,(26949/200000)⟩, ⟨42,12,true,(26949/200000)⟩, ⟨43,11,true,(134407/1000000)⟩, ⟨1,1,false,(138543/500000)⟩, ⟨1,2,true,(684331/1000000)⟩, ⟨3,11,false,(84921/250000)⟩, ⟨4,1,false,(270337/1000000)⟩, ⟨44,2,false,(205943/250000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((134387/1000000),(438179/1000000)), ((26949/200000),(270337/1000000)), ((684331/1000000),(771413/1000000)), ((136419/250000),(165533/250000)), ((21427/40000),(165533/250000)), ((136419/250000),(823659/1000000)), ((672171/1000000),(12186/15625)), ((64843/250000),(106779/250000)), ((419771/1000000),(272807/500000)), ((25147/40000),(823659/1000000)), ((471249/500000),1), ((134407/1000000),(84921/250000)), ((26949/200000),(123969/500000)), ((778587/1000000),1)]
def cutGroup12 : List Cut := [⟨5,2,false,(771413/1000000)⟩, ⟨5,10,true,(471249/500000)⟩, ⟨9,5,false,(823659/1000000)⟩, ⟨9,13,true,(778587/1000000)⟩, ⟨10,7,true,(111327/500000)⟩, ⟨50,7,true,(64843/250000)⟩, ⟨45,6,false,(12186/15625)⟩, ⟨46,9,false,(823659/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((18259/125000),(438179/1000000)), ((26949/200000),(270337/1000000)), ((684331/1000000),(771413/1000000)), ((136419/250000),(165533/250000)), ((21427/40000),(126489/200000)), ((136419/250000),(823659/1000000)), ((179979/250000),(12186/15625)), ((64843/250000),(193111/500000)), ((483809/1000000),(272807/500000)), ((159669/250000),(79283/100000)), ((471249/500000),1), ((18259/125000),(84921/250000)), ((26949/200000),(123969/500000)), ((778587/1000000),1)]
def cutGroup13 : List Cut := [⟨17,9,true,(159669/250000)⟩, ⟨20,7,false,(193111/500000)⟩, ⟨21,4,false,(126489/200000)⟩, ⟨21,8,true,(483809/1000000)⟩, ⟨21,9,false,(79283/100000)⟩, ⟨22,6,true,(179979/250000)⟩, ⟨47,0,true,(18259/125000)⟩, ⟨48,11,true,(18259/125000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def box14 : Box := [((18259/125000),(411807/1000000)), ((27883/200000),(118631/500000)), ((684331/1000000),(771413/1000000)), ((136419/250000),(126489/200000)), ((136419/250000),(126489/200000)), ((136419/250000),(813141/1000000)), ((179979/250000),(12186/15625)), ((64843/250000),(193111/500000)), ((483809/1000000),(272807/500000)), ((159669/250000),(79283/100000)), ((471249/500000),1), ((18259/125000),(84921/250000)), ((27883/200000),(123969/500000)), ((778587/1000000),1)]
def cutGroup14 : List Cut := [⟨49,5,false,(813141/1000000)⟩, ⟨26,0,false,(13689/31250)⟩, ⟨26,12,true,(27883/200000)⟩, ⟨27,1,true,(27883/200000)⟩, ⟨28,3,false,(126489/200000)⟩, ⟨28,4,true,(136419/250000)⟩, ⟨29,0,false,(411807/1000000)⟩, ⟨30,1,false,(118631/500000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some box14 := by
  decide +kernel

def cutGroup15 : List Cut := [⟨30,3,true,(560537/1000000)⟩, ⟨33,8,false,(535487/1000000)⟩, ⟨33,10,true,(474161/500000)⟩, ⟨34,12,false,(58307/250000)⟩, ⟨51,5,false,(100153/125000)⟩, ⟨38,5,true,(560537/1000000)⟩]
theorem cutCheck15 : refineBox coordinateFactors box14 cutGroup15 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state50, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck15
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hCFP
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
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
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
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  exact coordinate_bounds p hbox hs hstate50


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (4,9,7) false, Bracket.fact (8,9,7) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) false, Bracket.fact (3,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) false :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-178876107557/1000000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-177244711251/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    apply Bracket.fact_intro (0,4,6) false
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 6 true
            [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((-2911499247/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,6) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-54360109647/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-53523544651/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,6,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-10001544813/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-11073279097/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (0,7,9) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-298531544763/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,4,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((-165012815687/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,5,6) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-166042272331/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,1,6) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-141043297059/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,1,7) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((242376221/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,6,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-188417218273/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (2,6,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-17641734783/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (2,7,8) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-24220366311/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (2,7,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-778283127/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (3,5,7) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-9082589699/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb17 := (Bracket.fact (4,6,9) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-3037460293/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb18 := (Bracket.fact (1,7,8) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((4386605239/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (6,8,9) true) :: tb18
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
  have hf20 : SFact.Holds W (Bracket.fact (4,9,7) false) := by
    apply Bracket.fact_intro (4,9,7) false
    change sarea (W 4) (W 9) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 4 9 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (4,9,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (4,9,7) true) :: tb20
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,9,7) true hp,ht20⟩
    have hl := p.domain.triangle_checked (t := (3,4,9)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
          [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((33014919981/50000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb21 := (Bracket.fact (4,9,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨459, false, (59609979621/200000000000)⟩, ⟨345, false, (16134426459/40000000000)⟩, ⟨234, false, (39970397511/100000000000)⟩, ⟨35, false, (2934037759/3906250000)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨456, true, (160794398273/1000000000000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (28989295167/250000000000)⟩, ⟨45, true, (44865160009/100000000000)⟩, ⟨35, true, (125446380083/200000000000)⟩, ⟨25, true, (24844794599/125000000000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,9) true (59609979621/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((59609979621/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (16134426459/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((16134426459/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (39970397511/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((39970397511/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (2934037759/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((2934037759/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (160794398273/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-160794398273/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,6) true (28989295167/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-28989295167/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (44865160009/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-44865160009/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (125446380083/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-125446380083/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,5) true (24844794599/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-24844794599/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [[(1,[459]), (-1,[457]), (-1,[579]), (-1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,2,4,5,6⟩
def clause : Clause := [[(-1,[234, 356]), (-1,[235, 346]), (1,[236, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(1,[35, 457]), (-1,[45, 357]), (-1,[57, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause]
theorem clauses_hold (_p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [12, 11, 9], ⟨234, true, (301957/1000000)⟩⟩, ⟨.polynomial 0, [3, 12, 10], ⟨236, false, (26713/125000)⟩⟩, ⟨.polynomial 1, [11, 10, 8], ⟨345, true, (173397/500000)⟩⟩, ⟨.polynomial 2, [3, 8, 7], ⟨457, false, (2241/20000)⟩⟩, ⟨.polynomial 3, [2, 5, 3, 12, 13], ⟨235, false, (624923/1000000)⟩⟩, ⟨.polynomial 4, [20, 12, 19, 15, 0], ⟨57, true, (61461/500000)⟩⟩, ⟨.polynomial 5, [19, 13, 0, 3, 2], ⟨35, true, (752817/1000000)⟩⟩]
def state0 : List Endpoint := [⟨35, true, (752817/1000000)⟩, ⟨57, true, (61461/500000)⟩, ⟨235, false, (624923/1000000)⟩, ⟨457, false, (2241/20000)⟩, ⟨345, true, (173397/500000)⟩, ⟨236, false, (26713/125000)⟩, ⟨234, true, (301957/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hCFP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  exact false_of_endpoints (index := areaIndex (0,3,5))
    (l := 0) (u := 10) (low := (752817/1000000)) (high := (2934037759/3906250000))
    hstate0 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
  have hbox := BoundsRpmmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hCFP
  exact Stage1.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmmmmmm
