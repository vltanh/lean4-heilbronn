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

/-! The scalar contradiction of the CR/FS route Rpmmmmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmmmmpm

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

def facts : List SFact := [Bracket.fact (8,9,6) true, Bracket.fact (8,9,7) false, Bracket.fact (7,8,1) false, Bracket.fact (6,9,0) true, Bracket.fact (6,9,4) false, Bracket.fact (7,2,4) true, Bracket.fact (7,2,9) false, Bracket.fact (3,7,5) false, Bracket.fact (6,2,1) false, Bracket.fact (6,2,9) false, Bracket.fact (6,2,5) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (6,0,4) false, Bracket.fact (2,6,8) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (3,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb18 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,2,4) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (3,7,5) false) :: tb12
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .hull 5, .central true, .hull 3, false, true⟩, ⟨4, .central false, .hull 2, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht12 (by rfl)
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

def seeds : List Endpoint := [⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (143786283/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨289, true, (279/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (4,5,9) true (1329069793/2761000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((1329069793/2761000000))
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
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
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
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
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
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (342555187889/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((342555187889/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (143786283/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((143786283/251000000))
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [[(1,[25, 18]), (-1,[12, 58]), (-1,[28, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(1,[345, 136]), (-1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (-1,[124, 347]), (1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 5 2 7 8 9
def clause : Clause := [[(-1,[278, 59]), (-1,[789, 25]), (-1,[289, 57]), (1,[279, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(1,[67, 358]), (-1,[678, 35]), (-1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [[(-1,[25, 468]), (1,[258, 46]), (-1,[58, 246]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (1,[134, 256]), (-1,[124, 356]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 5 8 0 4 1 7
def clause : Clause := [[(-1,[14, 578]), (-1,[147, 58]), (-1,[17, 458]), (1,[47, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.supportPent (9,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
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
def terms : SignedPoly := earSupportTerms (0,2,3,4,5) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (3,5,8) 6
def clause : Clause := [[(1,[358]), (-1,[356]), (-1,[568]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (1,[14, 137]), (-1,[17, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [[(-1,[134, 179]), (1,[137, 149]), (-1,[139, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (-1,[135, 246]), (1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 3 6 0 2 5 8
def clause : Clause := [[(-1,[25, 368]), (1,[258, 36]), (-1,[58, 236]), (-1,[28, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.supportPent (2,1,9,7,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.six 1 7 2 3 4 5
def clause : Clause := [[(-1,[234, 157]), (-1,[345, 127]), (1,[245, 137]), (-1,[235, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨7,0,2,3,8⟩
def clause : Clause := [[(-1,[27, 378]), (1,[37, 278]), (-1,[78, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 2 6 3 4 1 7
def clause : Clause := [[(1,[134, 267]), (-1,[147, 236]), (-1,[137, 246]), (-1,[347, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 7 9 0 5 1 8
def clause : Clause := [[(-1,[15, 789]), (1,[158, 79]), (-1,[18, 579]), (-1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 7 9 2 5 1 6
def clause : Clause := [[(-1,[125, 679]), (1,[156, 279]), (-1,[126, 579]), (-1,[256, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C25.terms (by simpa [C25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C26.terms (by
      have h := p.upper_area.1
      norm_num [C26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C27.terms (by
      have h := p.upper_area.2
      norm_num [C27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 2 3 4 5 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,2,3) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,3,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,1,9,7,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [21, 67, 56], ⟨27, false, (63/125)⟩⟩, ⟨.polynomial 1, [16, 68, 30], ⟨78, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [78, 68, 76, 72, 21], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [76, 69, 0, 71, 24], ⟨18, true, (107453/1000000)⟩⟩, ⟨.polynomial 4, [80, 63, 77, 65, 26], ⟨123, true, (11851/125000)⟩⟩, ⟨.polynomial 5, [54, 49, 53, 50, 12], ⟨136, true, (137151/1000000)⟩⟩, ⟨.polynomial 6, [67, 41, 65, 53, 12], ⟨247, true, (164701/1000000)⟩⟩, ⟨.polynomial 7, [74, 62, 73, 63, 28], ⟨578, true, (131143/1000000)⟩⟩]
def state0 : List Endpoint := [⟨578, true, (131143/1000000)⟩, ⟨247, true, (164701/1000000)⟩, ⟨136, true, (137151/1000000)⟩, ⟨123, true, (11851/125000)⟩, ⟨18, true, (107453/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨78, false, (138099/200000)⟩, ⟨27, false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [76, 35, 74, 39, 9], ⟨59, true, (107811/1000000)⟩⟩, ⟨.polynomial 9, [6, 51, 75, 69, 18], ⟨38, true, (55607/500000)⟩⟩, ⟨.polynomial 10, [76, 35, 73, 2, 8], ⟨568, true, (22227/200000)⟩⟩, ⟨.polynomial 11, [70, 78, 46, 85, 4, 79, 28], ⟨127, true, (117007/1000000)⟩⟩, ⟨.polynomial 12, [64, 3, 35, 86, 63, 79, 27], ⟨279, true, (23381/250000)⟩⟩, ⟨.polynomial 13, [62, 80, 48, 85, 60, 81, 30], ⟨137, true, (38003/250000)⟩⟩, ⟨.polynomial 14, [39, 86, 76, 58, 77, 57, 19], ⟨67, true, (128681/1000000)⟩⟩, ⟨.polynomial 15, [89, 50, 71, 84, 82, 74, 18], ⟨27, true, (128681/1000000)⟩⟩]
def state1 : List Endpoint := [⟨27, true, (128681/1000000)⟩, ⟨67, true, (128681/1000000)⟩, ⟨137, true, (38003/250000)⟩, ⟨279, true, (23381/250000)⟩, ⟨127, true, (117007/1000000)⟩, ⟨568, true, (22227/200000)⟩, ⟨38, true, (55607/500000)⟩, ⟨59, true, (107811/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [90, 50, 82, 74, 13, 54, 25], ⟨46, true, (477/4000)⟩⟩, ⟨.polynomial 17, [78, 50, 76, 61, 12, 55, 23], ⟨256, true, (143901/1000000)⟩⟩, ⟨.polynomial 18, [87, 10, 53, 84, 83, 54, 19], ⟨47, true, (25433/250000)⟩⟩, ⟨.polynomial 19, [3, 86, 75], ⟨25, true, (314681/1000000)⟩⟩, ⟨.polynomial 20, [1, 87, 57], ⟨45, true, (71933/250000)⟩⟩, ⟨.polynomial 21, [6, 84, 46], ⟨78, true, (314681/1000000)⟩⟩, ⟨.polynomial 22, [78, 10, 54], ⟨125, true, (303007/1000000)⟩⟩, ⟨.polynomial 23, [5, 76, 12], ⟨258, true, (87009/250000)⟩⟩]
def state2 : List Endpoint := [⟨258, true, (87009/250000)⟩, ⟨125, true, (303007/1000000)⟩, ⟨78, true, (314681/1000000)⟩, ⟨45, true, (71933/250000)⟩, ⟨25, true, (314681/1000000)⟩, ⟨47, true, (25433/250000)⟩, ⟨256, true, (143901/1000000)⟩, ⟨46, true, (477/4000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [54, 26], ⟨469, true, (36929/250000)⟩⟩, ⟨.polynomial 25, [86], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 26, [65], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 27, [77], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [49, 84, 95, 12, 25, 43], ⟨78, false, (626307/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,8, true⟩, [50, 85, 96, 13, 49, 38], ⟨278, false, (690287/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [51, 86, 97, 14, 101, 4, 2], ⟨137, false, (95301/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [52, 87, 98, 15, 97, 7], ⟨578, true, (4389/31250)⟩⟩]
def state3 : List Endpoint := [⟨578, true, (4389/31250)⟩, ⟨137, false, (95301/200000)⟩, ⟨278, false, (690287/1000000)⟩, ⟨78, false, (626307/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨469, true, (36929/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [48, 66, 95, 15, 108, 93, 92], ⟨236, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [48, 1, 11, 100, 51, 38], ⟨378, false, (32063/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,2, true⟩, [5, 59, 97, 19, 33, 54], ⟨26, false, (477567/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, false⟩, [6, 60, 98, 20, 15, 91, 44], ⟨256, false, (529531/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,7, false⟩, [7, 61, 99, 21, 20, 6], ⟨267, false, (466179/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [8, 62, 100, 22, 16, 74, 73], ⟨456, true, (24383/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [9, 63, 101, 23, 104, 6], ⟨568, true, (61953/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [53, 87, 97, 6, 27, 25, 74], ⟨167, true, (52349/500000)⟩⟩]
def state4 : List Endpoint := [⟨167, true, (52349/500000)⟩, ⟨568, true, (61953/500000)⟩, ⟨456, true, (24383/200000)⟩, ⟨267, false, (466179/1000000)⟩, ⟨256, false, (529531/1000000)⟩, ⟨26, false, (477567/1000000)⟩, ⟨378, false, (32063/62500)⟩, ⟨236, true, (28993/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [51, 74, 93, 98, 20, 19, 106], ⟨56, true, (348777/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [52, 75, 94, 99, 97, 78, 9], ⟨567, true, (19937/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [52, 74, 30, 98, 9, 86, 36], ⟨367, true, (100437/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [51, 71, 30, 99, 101, 5, 18], ⟨467, true, (103349/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [51, 6, 88, 92, 120, 119, 24], ⟨26, true, (17469/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [52, 7, 89, 93, 19, 104, 22], ⟨126, true, (153187/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [53, 8, 90, 94, 18, 49], ⟨156, false, (36313/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,9, true⟩, [54, 9, 91, 95, 51, 49], ⟨569, false, (293719/500000)⟩⟩]
def state5 : List Endpoint := [⟨569, false, (293719/500000)⟩, ⟨156, false, (36313/62500)⟩, ⟨126, true, (153187/500000)⟩, ⟨26, true, (17469/125000)⟩, ⟨467, true, (103349/1000000)⟩, ⟨367, true, (100437/1000000)⟩, ⟨567, true, (19937/200000)⟩, ⟨56, true, (348777/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨569, false, (293719/500000)⟩, ⟨156, false, (36313/62500)⟩, ⟨126, true, (153187/500000)⟩, ⟨26, true, (17469/125000)⟩, ⟨467, true, (103349/1000000)⟩, ⟨367, true, (100437/1000000)⟩, ⟨567, true, (19937/200000)⟩, ⟨56, true, (348777/1000000)⟩, ⟨167, true, (52349/500000)⟩, ⟨568, true, (61953/500000)⟩, ⟨267, false, (466179/1000000)⟩, ⟨256, false, (529531/1000000)⟩, ⟨26, false, (477567/1000000)⟩, ⟨378, false, (32063/62500)⟩, ⟨236, true, (28993/250000)⟩, ⟨578, true, (4389/31250)⟩, ⟨137, false, (95301/200000)⟩, ⟨278, false, (690287/1000000)⟩, ⟨78, false, (626307/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨125, true, (303007/1000000)⟩, ⟨25, true, (314681/1000000)⟩, ⟨256, true, (143901/1000000)⟩, ⟨46, true, (477/4000)⟩, ⟨38, true, (55607/500000)⟩, ⟨18, true, (107453/1000000)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (143786283/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 28, 30, 31, 38, 44, 47, 48, 49, 51, 53, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 76, 79, 80, 82, 83, 84, 85, 87, 88, 89, 92, 93, 94, 96, 97, 98, 101, 102, 104, 105, 106, 107, 108, 111, 112, 113, 114, 115, 116, 119, 120, 121, 124] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [13, 49, 59, 5, 80, 76, 27], ⟨16, true, (95829/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [14, 50, 60, 6, 67, 58, 57], ⟨456, true, (63359/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [33, 55, 57, 59, 27, 9, 1], ⟨67, true, (140483/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [4, 11, 9, 56, 26, 85, 6], ⟨27, true, (14043/100000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [4, 52, 55, 10, 26, 6, 72], ⟨127, true, (160027/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [34, 52, 56, 20, 84, 32, 80], ⟨17, true, (47449/500000)⟩⟩, ⟨.polynomial 28, [29, 48], ⟨24, true, (24661/125000)⟩⟩, ⟨.polynomial 0, [3, 85, 76], ⟨25, true, (32643/100000)⟩⟩]
def state6 : List Endpoint := [⟨25, true, (32643/100000)⟩, ⟨24, true, (24661/125000)⟩, ⟨17, true, (47449/500000)⟩, ⟨127, true, (160027/1000000)⟩, ⟨27, true, (14043/100000)⟩, ⟨67, true, (140483/1000000)⟩, ⟨456, true, (63359/500000)⟩, ⟨16, true, (95829/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 29, [5, 82, 57], ⟨78, true, (326483/1000000)⟩⟩, ⟨.polynomial 30, [23, 80, 73], ⟨234, true, (75493/250000)⟩⟩, ⟨.polynomial 31, [79, 5, 63], ⟨125, true, (346027/1000000)⟩⟩, ⟨.polynomial 32, [35, 78, 20], ⟨258, true, (360807/1000000)⟩⟩, ⟨.polynomial 33, [76, 73, 10], ⟨345, true, (156359/500000)⟩⟩, ⟨.polynomial 34, [77, 18, 17], ⟨347, true, (148393/500000)⟩⟩, ⟨.polynomial 35, [75, 73, 23], ⟨358, true, (154953/500000)⟩⟩, ⟨.polynomial 2, [98, 92, 7, 41, 59], ⟨28, true, (23011/200000)⟩⟩]
def state7 : List Endpoint := [⟨28, true, (23011/200000)⟩, ⟨358, true, (154953/500000)⟩, ⟨347, true, (148393/500000)⟩, ⟨345, true, (156359/500000)⟩, ⟨258, true, (360807/1000000)⟩, ⟨125, true, (346027/1000000)⟩, ⟨234, true, (75493/250000)⟩, ⟨78, true, (326483/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 3, [98, 93, 0, 95, 62], ⟨18, true, (54523/500000)⟩⟩, ⟨.polynomial 36, [7, 79, 38, 4, 37], ⟨235, true, (149383/500000)⟩⟩, ⟨.polynomial 37, [99, 87, 96, 0, 64], ⟨357, true, (1523/15625)⟩⟩, ⟨.polynomial 7, [97, 7, 96, 88, 65], ⟨578, true, (142169/1000000)⟩⟩, ⟨.polynomial 38, [100, 75, 14, 85, 36], ⟨14, true, (4107/40000)⟩⟩, ⟨.polynomial 39, [86, 71, 81, 76, 37], ⟨149, true, (20197/200000)⟩⟩, ⟨.polynomial 9, [6, 7, 99, 95, 56], ⟨38, true, (59689/500000)⟩⟩, ⟨.polynomial 10, [100, 72, 97, 3, 41], ⟨568, true, (62081/500000)⟩⟩]
def state8 : List Endpoint := [⟨568, true, (62081/500000)⟩, ⟨38, true, (59689/500000)⟩, ⟨149, true, (20197/200000)⟩, ⟨14, true, (4107/40000)⟩, ⟨578, true, (142169/1000000)⟩, ⟨357, true, (1523/15625)⟩, ⟨235, true, (149383/500000)⟩, ⟨18, true, (54523/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 13, [89, 102, 79, 105, 10, 103, 66], ⟨137, true, (154409/1000000)⟩⟩, ⟨.polynomial 40, [12, 27, 83, 39, 87, 96, 45], ⟨256, true, (29063/125000)⟩⟩, ⟨.polynomial 41, [5, 7, 81, 107, 20, 13, 45], ⟨47, true, (21957/200000)⟩⟩, ⟨.polynomial 42, [19, 86, 104, 41, 11, 88, 61], ⟨36, true, (144809/1000000)⟩⟩, ⟨.polynomial 16, [20, 82, 105, 99, 12, 26, 62], ⟨46, true, (32609/250000)⟩⟩, ⟨.polynomial 43, [19, 82, 94, 98, 50, 86, 66], ⟨357, true, (26669/250000)⟩⟩, ⟨.polynomial 44, [70, 104, 6], ⟨56, false, (659333/1000000)⟩⟩, ⟨.polynomial 23, [5, 98, 7], ⟨258, true, (224833/500000)⟩⟩]
def state9 : List Endpoint := [⟨258, true, (224833/500000)⟩, ⟨56, false, (659333/1000000)⟩, ⟨357, true, (26669/250000)⟩, ⟨46, true, (32609/250000)⟩, ⟨36, true, (144809/1000000)⟩, ⟨47, true, (21957/200000)⟩, ⟨256, true, (29063/125000)⟩, ⟨137, true, (154409/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨258, true, (224833/500000)⟩, ⟨56, false, (659333/1000000)⟩, ⟨357, true, (26669/250000)⟩, ⟨46, true, (32609/250000)⟩, ⟨36, true, (144809/1000000)⟩, ⟨47, true, (21957/200000)⟩, ⟨256, true, (29063/125000)⟩, ⟨137, true, (154409/1000000)⟩, ⟨38, true, (59689/500000)⟩, ⟨149, true, (20197/200000)⟩, ⟨235, true, (149383/500000)⟩, ⟨18, true, (54523/500000)⟩, ⟨28, true, (23011/200000)⟩, ⟨345, true, (156359/500000)⟩, ⟨125, true, (346027/1000000)⟩, ⟨234, true, (75493/250000)⟩, ⟨78, true, (326483/1000000)⟩, ⟨25, true, (32643/100000)⟩, ⟨24, true, (24661/125000)⟩, ⟨27, true, (14043/100000)⟩, ⟨67, true, (140483/1000000)⟩, ⟨456, true, (63359/500000)⟩, ⟨569, false, (293719/500000)⟩, ⟨126, true, (153187/500000)⟩, ⟨567, true, (19937/200000)⟩, ⟨267, false, (466179/1000000)⟩, ⟨256, false, (529531/1000000)⟩, ⟨26, false, (477567/1000000)⟩, ⟨236, true, (28993/250000)⟩, ⟨278, false, (690287/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (143786283/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 14, 15, 16, 19, 21, 22, 23, 24, 25, 28, 29, 30, 32, 34, 38, 42, 43, 44, 46, 49, 52, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 45, [23, 25], ⟨127, true, (166759/1000000)⟩⟩, ⟨.polynomial 25, [16], ⟨123, true, (75493/250000)⟩⟩, ⟨.polynomial 27, [15], ⟨135, false, (343641/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [52, 73, 81, 22, 15, 46], ⟨78, false, (124943/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [53, 74, 82, 23, 84, 2, 1], ⟨137, false, (22439/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [54, 75, 83, 24, 9, 33, 68], ⟨367, true, (103079/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [55, 76, 84, 25, 83, 6], ⟨578, true, (77073/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [52, 66, 85, 12, 83, 16, 61], ⟨179, true, (23519/250000)⟩⟩]
def state10 : List Endpoint := [⟨179, true, (23519/250000)⟩, ⟨578, true, (77073/500000)⟩, ⟨367, true, (103079/1000000)⟩, ⟨137, false, (22439/50000)⟩, ⟨78, false, (124943/200000)⟩, ⟨135, false, (343641/500000)⟩, ⟨123, true, (75493/250000)⟩, ⟨127, true, (166759/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [52, 64, 83, 11, 91, 23, 82], ⟨236, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,6, true⟩, [10, 33, 29, 87, 36, 35], ⟨267, false, (55873/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [53, 3, 26, 88, 56, 45], ⟨378, false, (256431/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,2, true⟩, [7, 63, 86, 31, 42, 59], ⟨26, false, (19093/40000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, false⟩, [8, 64, 87, 32, 29, 82, 49], ⟨256, false, (32937/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [9, 65, 88, 33, 90, 6], ⟨568, true, (126261/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [56, 80, 86, 5, 13, 21, 71], ⟨167, true, (56023/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [54, 71, 83, 87, 34, 20, 31], ⟨67, true, (72319/500000)⟩⟩]
def state11 : List Endpoint := [⟨67, true, (72319/500000)⟩, ⟨167, true, (56023/500000)⟩, ⟨568, true, (126261/1000000)⟩, ⟨256, false, (32937/62500)⟩, ⟨26, false, (19093/40000)⟩, ⟨378, false, (256431/500000)⟩, ⟨267, false, (55873/125000)⟩, ⟨236, true, (118809/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [55, 72, 84, 88, 86, 75, 9], ⟨567, true, (6351/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [53, 38, 80, 83, 100, 35, 34], ⟨26, true, (147567/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [54, 39, 81, 84, 16, 91, 32], ⟨126, true, (164437/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [55, 40, 82, 85, 16, 53], ⟨156, false, (279093/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [9, 72, 81, 14, 33, 79, 78], ⟨456, true, (66421/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [55, 76, 78, 80, 36, 31, 19], ⟨237, true, (149901/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [2, 7, 5, 77, 39, 104, 4], ⟨27, true, (37237/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [45, 74, 76, 6, 37, 4, 92], ⟨127, true, (213/1250)⟩⟩]
def state12 : List Endpoint := [⟨127, true, (213/1250)⟩, ⟨27, true, (37237/250000)⟩, ⟨237, true, (149901/500000)⟩, ⟨456, true, (66421/500000)⟩, ⟨156, false, (279093/500000)⟩, ⟨126, true, (164437/500000)⟩, ⟨26, true, (147567/1000000)⟩, ⟨567, true, (6351/62500)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨127, true, (213/1250)⟩, ⟨27, true, (37237/250000)⟩, ⟨237, true, (149901/500000)⟩, ⟨456, true, (66421/500000)⟩, ⟨126, true, (164437/500000)⟩, ⟨567, true, (6351/62500)⟩, ⟨67, true, (72319/500000)⟩, ⟨568, true, (126261/1000000)⟩, ⟨256, false, (32937/62500)⟩, ⟨26, false, (19093/40000)⟩, ⟨267, false, (55873/125000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨179, true, (23519/250000)⟩, ⟨578, true, (77073/500000)⟩, ⟨137, false, (22439/50000)⟩, ⟨78, false, (124943/200000)⟩, ⟨135, false, (343641/500000)⟩, ⟨123, true, (75493/250000)⟩, ⟨357, true, (26669/250000)⟩, ⟨256, true, (29063/125000)⟩, ⟨38, true, (59689/500000)⟩, ⟨18, true, (54523/500000)⟩, ⟨25, true, (32643/100000)⟩, ⟨278, false, (690287/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (143786283/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 5, 7, 8, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 26, 30, 32, 35, 41, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [26, 43, 46, 13, 71, 21, 68], ⟨17, true, (95107/1000000)⟩⟩, ⟨.polynomial 28, [23, 39], ⟨24, true, (102327/500000)⟩⟩, ⟨.polynomial 0, [3, 72, 64], ⟨25, true, (83737/250000)⟩⟩, ⟨.polynomial 29, [9, 70, 48], ⟨78, true, (165319/500000)⟩⟩, ⟨.polynomial 30, [15, 68, 63], ⟨234, true, (304809/1000000)⟩⟩, ⟨.polynomial 31, [67, 5, 53], ⟨125, true, (891/2500)⟩⟩, ⟨.polynomial 32, [25, 67, 13], ⟨258, true, (90353/200000)⟩⟩, ⟨.polynomial 33, [66, 63, 10], ⟨345, true, (159421/500000)⟩⟩]
def state13 : List Endpoint := [⟨345, true, (159421/500000)⟩, ⟨258, true, (90353/200000)⟩, ⟨125, true, (891/2500)⟩, ⟨234, true, (304809/1000000)⟩, ⟨78, true, (165319/500000)⟩, ⟨25, true, (83737/250000)⟩, ⟨24, true, (102327/500000)⟩, ⟨17, true, (95107/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 35, [64, 62, 15], ⟨358, true, (312261/1000000)⟩⟩, ⟨.polynomial 2, [84, 78, 6, 29, 49], ⟨28, true, (14907/125000)⟩⟩, ⟨.polynomial 3, [84, 79, 0, 81, 52], ⟨18, true, (27403/250000)⟩⟩, ⟨.polynomial 36, [6, 68, 28, 3, 35], ⟨235, true, (62593/200000)⟩⟩, ⟨.polynomial 7, [82, 5, 81, 74, 54], ⟨578, true, (154429/1000000)⟩⟩, ⟨.polynomial 38, [85, 63, 12, 73, 27], ⟨14, true, (3413/31250)⟩⟩, ⟨.polynomial 39, [74, 26, 69, 64, 28], ⟨149, true, (108241/1000000)⟩⟩, ⟨.polynomial 9, [5, 6, 84, 81, 46], ⟨38, true, (7579/62500)⟩⟩]
def state14 : List Endpoint := [⟨38, true, (7579/62500)⟩, ⟨149, true, (108241/1000000)⟩, ⟨14, true, (3413/31250)⟩, ⟨578, true, (154429/1000000)⟩, ⟨235, true, (62593/200000)⟩, ⟨18, true, (27403/250000)⟩, ⟨28, true, (14907/125000)⟩, ⟨358, true, (312261/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 10, [85, 61, 83, 3, 31], ⟨568, true, (126303/1000000)⟩⟩, ⟨.polynomial 40, [9, 21, 70, 28, 74, 81, 41], ⟨256, true, (123077/500000)⟩⟩, ⟨.polynomial 41, [4, 36, 68, 91, 17, 10, 34], ⟨47, true, (14813/125000)⟩⟩, ⟨.polynomial 42, [16, 73, 88, 30, 9, 75, 50], ⟨36, true, (37141/250000)⟩⟩, ⟨.polynomial 43, [15, 68, 80, 82, 37, 72, 54], ⟨357, true, (54707/500000)⟩⟩, ⟨.polynomial 46, [16, 69, 13, 21, 9, 71, 56], ⟨137, true, (32401/200000)⟩⟩, ⟨.polynomial 44, [59, 89, 5], ⟨56, false, (82149/125000)⟩⟩, ⟨.polynomial 23, [5, 84, 6], ⟨258, true, (465457/1000000)⟩⟩]
def state15 : List Endpoint := [⟨258, true, (465457/1000000)⟩, ⟨56, false, (82149/125000)⟩, ⟨137, true, (32401/200000)⟩, ⟨357, true, (54707/500000)⟩, ⟨36, true, (37141/250000)⟩, ⟨47, true, (14813/125000)⟩, ⟨256, true, (123077/500000)⟩, ⟨568, true, (126303/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 45, [28, 34], ⟨127, true, (185177/1000000)⟩⟩, ⟨.polynomial 25, [20], ⟨123, true, (304809/1000000)⟩⟩, ⟨.polynomial 27, [18], ⟨135, false, (340579/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [69, 89, 97, 28, 17, 64], ⟨78, false, (624149/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [70, 90, 98, 29, 100, 2, 1], ⟨137, false, (110981/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [71, 91, 99, 30, 9, 40, 85], ⟨367, true, (103967/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [72, 92, 100, 31, 99, 6], ⟨578, true, (78137/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [69, 83, 101, 12, 99, 16, 78], ⟨179, true, (47527/500000)⟩⟩]
def state16 : List Endpoint := [⟨179, true, (47527/500000)⟩, ⟨578, true, (78137/500000)⟩, ⟨367, true, (103967/1000000)⟩, ⟨137, false, (110981/250000)⟩, ⟨78, false, (624149/1000000)⟩, ⟨135, false, (340579/500000)⟩, ⟨123, true, (304809/1000000)⟩, ⟨127, true, (185177/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 2,6, true⟩, [9, 37, 38, 102, 41, 40], ⟨267, false, (222369/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [70, 2, 29, 103, 72, 62], ⟨378, false, (512839/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,2, true⟩, [6, 79, 101, 40, 59, 75], ⟨26, false, (238619/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [7, 80, 102, 41, 110, 37, 101], ⟨236, true, (61907/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, false⟩, [8, 81, 103, 42, 33, 98, 67], ⟨256, false, (1642/3125)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [9, 82, 104, 43, 106, 6], ⟨568, true, (126693/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [74, 97, 102, 2, 13, 16, 88], ⟨167, true, (1808/15625)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [72, 88, 100, 103, 40, 20, 35], ⟨67, true, (30537/200000)⟩⟩]
def state17 : List Endpoint := [⟨67, true, (30537/200000)⟩, ⟨167, true, (1808/15625)⟩, ⟨568, true, (126693/1000000)⟩, ⟨256, false, (1642/3125)⟩, ⟨236, true, (61907/500000)⟩, ⟨26, false, (238619/500000)⟩, ⟨378, false, (512839/1000000)⟩, ⟨267, false, (222369/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨67, true, (30537/200000)⟩, ⟨167, true, (1808/15625)⟩, ⟨568, true, (126693/1000000)⟩, ⟨256, false, (1642/3125)⟩, ⟨236, true, (61907/500000)⟩, ⟨26, false, (238619/500000)⟩, ⟨378, false, (512839/1000000)⟩, ⟨267, false, (222369/500000)⟩, ⟨179, true, (47527/500000)⟩, ⟨578, true, (78137/500000)⟩, ⟨367, true, (103967/1000000)⟩, ⟨137, false, (110981/250000)⟩, ⟨78, false, (624149/1000000)⟩, ⟨135, false, (340579/500000)⟩, ⟨123, true, (304809/1000000)⟩, ⟨127, true, (185177/1000000)⟩, ⟨357, true, (54707/500000)⟩, ⟨256, true, (123077/500000)⟩, ⟨38, true, (7579/62500)⟩, ⟨235, true, (62593/200000)⟩, ⟨18, true, (27403/250000)⟩, ⟨345, true, (159421/500000)⟩, ⟨125, true, (891/2500)⟩, ⟨234, true, (304809/1000000)⟩, ⟨25, true, (83737/250000)⟩, ⟨24, true, (102327/500000)⟩, ⟨456, true, (66421/500000)⟩, ⟨278, false, (690287/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (143786283/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 22, 24, 28, 29, 32, 34, 35, 37, 38, 43, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [37, 53, 65, 68, 66, 56, 9], ⟨567, true, (25479/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [35, 27, 61, 64, 80, 26, 25], ⟨26, true, (150133/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [36, 28, 62, 65, 16, 71, 24], ⟨126, true, (33247/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [37, 29, 63, 66, 16, 35], ⟨156, false, (554041/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [10, 53, 62, 14, 25, 60, 59], ⟨456, true, (66977/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [37, 57, 59, 61, 28, 24, 19], ⟨237, true, (153063/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [2, 7, 5, 58, 30, 84, 4], ⟨27, true, (153121/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [37, 54, 57, 16, 82, 27, 79], ⟨17, true, (47591/500000)⟩⟩]
def state18 : List Endpoint := [⟨17, true, (47591/500000)⟩, ⟨27, true, (153121/1000000)⟩, ⟨237, true, (153063/500000)⟩, ⟨456, true, (66977/500000)⟩, ⟨156, false, (554041/1000000)⟩, ⟨126, true, (33247/100000)⟩, ⟨26, true, (150133/1000000)⟩, ⟨567, true, (25479/250000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 28, [32, 50], ⟨24, true, (104997/500000)⟩⟩, ⟨.polynomial 0, [2, 83, 75], ⟨25, true, (339121/1000000)⟩⟩, ⟨.polynomial 29, [10, 81, 59], ⟨78, true, (67737/200000)⟩⟩, ⟨.polynomial 30, [15, 79, 74], ⟨234, true, (154907/500000)⟩⟩, ⟨.polynomial 31, [78, 27, 64], ⟨125, true, (371177/1000000)⟩⟩, ⟨.polynomial 32, [30, 78, 15], ⟨258, true, (465847/1000000)⟩⟩, ⟨.polynomial 33, [77, 74, 9], ⟨345, true, (159977/500000)⟩⟩, ⟨.polynomial 35, [75, 73, 17], ⟨358, true, (312693/1000000)⟩⟩]
def state19 : List Endpoint := [⟨358, true, (312693/1000000)⟩, ⟨345, true, (159977/500000)⟩, ⟨258, true, (465847/1000000)⟩, ⟨125, true, (371177/1000000)⟩, ⟨234, true, (154907/500000)⟩, ⟨78, true, (67737/200000)⟩, ⟨25, true, (339121/1000000)⟩, ⟨24, true, (104997/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 2, [95, 89, 6, 34, 60], ⟨28, true, (60277/500000)⟩⟩, ⟨.polynomial 3, [95, 90, 0, 92, 63], ⟨18, true, (109787/1000000)⟩⟩, ⟨.polynomial 36, [6, 79, 32, 3, 46], ⟨235, true, (63527/200000)⟩⟩, ⟨.polynomial 7, [93, 5, 92, 85, 65], ⟨578, true, (156327/1000000)⟩⟩, ⟨.polynomial 38, [96, 74, 12, 84, 31], ⟨14, true, (55241/500000)⟩⟩, ⟨.polynomial 39, [85, 29, 80, 75, 32], ⟨149, true, (2759/25000)⟩⟩, ⟨.polynomial 9, [5, 6, 95, 92, 57], ⟨38, true, (121809/1000000)⟩⟩, ⟨.polynomial 10, [96, 72, 94, 3, 35], ⟨568, true, (126701/1000000)⟩⟩]
def state20 : List Endpoint := [⟨568, true, (126701/1000000)⟩, ⟨38, true, (121809/1000000)⟩, ⟨149, true, (2759/25000)⟩, ⟨14, true, (55241/500000)⟩, ⟨578, true, (156327/1000000)⟩, ⟨235, true, (63527/200000)⟩, ⟨18, true, (109787/1000000)⟩, ⟨28, true, (60277/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 40, [9, 21, 81, 28, 85, 92, 52], ⟨256, true, (125097/500000)⟩⟩, ⟨.polynomial 41, [4, 41, 79, 102, 17, 10, 38], ⟨47, true, (60201/500000)⟩⟩, ⟨.polynomial 42, [16, 84, 99, 30, 9, 86, 61], ⟨36, true, (38327/250000)⟩⟩, ⟨.polynomial 43, [15, 79, 91, 93, 41, 83, 65], ⟨357, true, (55123/500000)⟩⟩, ⟨.polynomial 46, [16, 80, 13, 43, 9, 82, 67], ⟨137, true, (42609/250000)⟩⟩, ⟨.polynomial 44, [70, 100, 5], ⟨56, false, (328397/500000)⟩⟩, ⟨.polynomial 23, [5, 95, 6], ⟨258, true, (93979/200000)⟩⟩, ⟨.polynomial 45, [28, 38], ⟨127, true, (46983/250000)⟩⟩]
def state21 : List Endpoint := [⟨127, true, (46983/250000)⟩, ⟨258, true, (93979/200000)⟩, ⟨56, false, (328397/500000)⟩, ⟨137, true, (42609/250000)⟩, ⟨357, true, (55123/500000)⟩, ⟨36, true, (38327/250000)⟩, ⟨47, true, (60201/500000)⟩, ⟨256, true, (125097/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨127, true, (46983/250000)⟩, ⟨258, true, (93979/200000)⟩, ⟨56, false, (328397/500000)⟩, ⟨137, true, (42609/250000)⟩, ⟨357, true, (55123/500000)⟩, ⟨36, true, (38327/250000)⟩, ⟨47, true, (60201/500000)⟩, ⟨256, true, (125097/500000)⟩, ⟨38, true, (121809/1000000)⟩, ⟨149, true, (2759/25000)⟩, ⟨235, true, (63527/200000)⟩, ⟨18, true, (109787/1000000)⟩, ⟨28, true, (60277/500000)⟩, ⟨345, true, (159977/500000)⟩, ⟨125, true, (371177/1000000)⟩, ⟨234, true, (154907/500000)⟩, ⟨78, true, (67737/200000)⟩, ⟨25, true, (339121/1000000)⟩, ⟨24, true, (104997/500000)⟩, ⟨27, true, (153121/1000000)⟩, ⟨237, true, (153063/500000)⟩, ⟨456, true, (66977/500000)⟩, ⟨567, true, (25479/250000)⟩, ⟨67, true, (30537/200000)⟩, ⟨256, false, (1642/3125)⟩, ⟨236, true, (61907/500000)⟩, ⟨26, false, (238619/500000)⟩, ⟨278, false, (690287/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (143786283/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 13, 14, 15, 17, 19, 20, 21, 22, 23, 25, 26, 27, 31, 32, 35, 36, 37, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 25, [15], ⟨123, true, (154907/500000)⟩⟩, ⟨.polynomial 27, [14], ⟨135, false, (340023/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [48, 68, 76, 21, 14, 43], ⟨78, false, (311987/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [49, 69, 77, 22, 79, 2, 1], ⟨137, false, (442437/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [50, 70, 78, 23, 9, 29, 64], ⟨367, true, (105281/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [51, 71, 79, 24, 78, 6], ⟨578, true, (19609/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [48, 62, 80, 12, 78, 15, 57], ⟨179, true, (95339/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,6, true⟩, [9, 29, 30, 81, 33, 31], ⟨267, false, (11089/25000)⟩⟩]
def state22 : List Endpoint := [⟨267, false, (11089/25000)⟩, ⟨179, true, (95339/1000000)⟩, ⟨578, true, (19609/125000)⟩, ⟨367, true, (105281/1000000)⟩, ⟨137, false, (442437/1000000)⟩, ⟨78, false, (311987/500000)⟩, ⟨135, false, (340023/500000)⟩, ⟨123, true, (154907/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [49, 2, 24, 82, 51, 41], ⟨378, false, (512833/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,2, true⟩, [6, 58, 80, 32, 38, 54], ⟨26, false, (477211/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [7, 59, 81, 33, 89, 30, 80], ⟨236, true, (24953/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, false⟩, [8, 60, 82, 34, 28, 77, 46], ⟨256, false, (52473/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [9, 61, 83, 35, 85, 6], ⟨568, true, (126817/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [53, 76, 81, 2, 13, 16, 67], ⟨167, true, (14661/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [51, 67, 79, 82, 33, 20, 30], ⟨67, true, (155771/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [52, 68, 80, 83, 81, 71, 9], ⟨567, true, (51/500)⟩⟩]
def state23 : List Endpoint := [⟨567, true, (51/500)⟩, ⟨67, true, (155771/1000000)⟩, ⟨167, true, (14661/125000)⟩, ⟨568, true, (126817/1000000)⟩, ⟨256, false, (52473/100000)⟩, ⟨236, true, (24953/200000)⟩, ⟨26, false, (477211/1000000)⟩, ⟨378, false, (512833/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [50, 37, 76, 79, 95, 34, 33], ⟨26, true, (15167/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [51, 38, 77, 80, 16, 86, 31], ⟨126, true, (169123/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [52, 39, 78, 81, 16, 50], ⟨156, false, (553289/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [10, 68, 77, 14, 32, 75, 74], ⟨456, true, (134157/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [52, 72, 74, 76, 35, 30, 19], ⟨237, true, (311077/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [2, 7, 5, 73, 38, 99, 4], ⟨27, true, (31007/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [52, 69, 72, 16, 97, 33, 94], ⟨17, true, (19041/200000)⟩⟩, ⟨.polynomial 28, [40, 65], ⟨24, true, (21261/100000)⟩⟩]
def state24 : List Endpoint := [⟨24, true, (21261/100000)⟩, ⟨17, true, (19041/200000)⟩, ⟨27, true, (31007/200000)⟩, ⟨237, true, (311077/1000000)⟩, ⟨456, true, (134157/1000000)⟩, ⟨156, false, (553289/1000000)⟩, ⟨126, true, (169123/500000)⟩, ⟨26, true, (15167/100000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 0, [2, 98, 90], ⟨25, true, (68207/200000)⟩⟩, ⟨.polynomial 29, [10, 96, 74], ⟨78, true, (341771/1000000)⟩⟩, ⟨.polynomial 30, [15, 94, 89], ⟨234, true, (62153/200000)⟩⟩, ⟨.polynomial 31, [93, 27, 79], ⟨125, true, (93483/250000)⟩⟩, ⟨.polynomial 32, [35, 93, 15], ⟨258, true, (470011/1000000)⟩⟩, ⟨.polynomial 33, [92, 89, 9], ⟨345, true, (320157/1000000)⟩⟩, ⟨.polynomial 35, [90, 88, 17], ⟨358, true, (312817/1000000)⟩⟩, ⟨.polynomial 2, [110, 104, 6, 39, 75], ⟨28, true, (121031/1000000)⟩⟩]
def state25 : List Endpoint := [⟨28, true, (121031/1000000)⟩, ⟨358, true, (312817/1000000)⟩, ⟨345, true, (320157/1000000)⟩, ⟨258, true, (470011/1000000)⟩, ⟨125, true, (93483/250000)⟩, ⟨234, true, (62153/200000)⟩, ⟨78, true, (341771/1000000)⟩, ⟨25, true, (68207/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨28, true, (121031/1000000)⟩, ⟨358, true, (312817/1000000)⟩, ⟨345, true, (320157/1000000)⟩, ⟨258, true, (470011/1000000)⟩, ⟨125, true, (93483/250000)⟩, ⟨234, true, (62153/200000)⟩, ⟨78, true, (341771/1000000)⟩, ⟨25, true, (68207/200000)⟩, ⟨24, true, (21261/100000)⟩, ⟨17, true, (19041/200000)⟩, ⟨27, true, (31007/200000)⟩, ⟨237, true, (311077/1000000)⟩, ⟨456, true, (134157/1000000)⟩, ⟨126, true, (169123/500000)⟩, ⟨567, true, (51/500)⟩, ⟨67, true, (155771/1000000)⟩, ⟨256, false, (52473/100000)⟩, ⟨236, true, (24953/200000)⟩, ⟨26, false, (477211/1000000)⟩, ⟨267, false, (11089/25000)⟩, ⟨179, true, (95339/1000000)⟩, ⟨137, false, (442437/1000000)⟩, ⟨78, false, (311987/500000)⟩, ⟨135, false, (340023/500000)⟩, ⟨123, true, (154907/500000)⟩, ⟨127, true, (46983/250000)⟩, ⟨357, true, (55123/500000)⟩, ⟨278, false, (690287/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (143786283/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 20, 21, 22, 24, 25, 28, 29, 30, 31, 32, 36, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 3, [78, 73, 0, 75, 46], ⟨18, true, (27463/250000)⟩⟩, ⟨.polynomial 36, [6, 62, 25, 3, 29], ⟨235, true, (40063/125000)⟩⟩, ⟨.polynomial 7, [76, 5, 75, 68, 48], ⟨578, true, (19611/125000)⟩⟩, ⟨.polynomial 38, [79, 57, 12, 67, 24], ⟨14, true, (27719/250000)⟩⟩, ⟨.polynomial 39, [68, 24, 63, 58, 25], ⟨149, true, (27751/250000)⟩⟩, ⟨.polynomial 9, [5, 6, 78, 75, 40], ⟨38, true, (24401/200000)⟩⟩, ⟨.polynomial 10, [79, 55, 77, 3, 28], ⟨568, true, (6341/50000)⟩⟩, ⟨.polynomial 40, [9, 20, 64, 24, 68, 75, 35], ⟨256, true, (12661/50000)⟩⟩]
def state26 : List Endpoint := [⟨256, true, (12661/50000)⟩, ⟨568, true, (6341/50000)⟩, ⟨38, true, (24401/200000)⟩, ⟨149, true, (27751/250000)⟩, ⟨14, true, (27719/250000)⟩, ⟨578, true, (19611/125000)⟩, ⟨235, true, (40063/125000)⟩, ⟨18, true, (27463/250000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 41, [4, 34, 62, 85, 17, 10, 31], ⟨47, true, (120837/1000000)⟩⟩, ⟨.polynomial 42, [16, 67, 82, 26, 9, 69, 44], ⟨36, true, (3859/25000)⟩⟩, ⟨.polynomial 43, [15, 62, 74, 76, 34, 66, 48], ⟨357, true, (55439/500000)⟩⟩, ⟨.polynomial 46, [16, 63, 13, 36, 9, 65, 50], ⟨137, true, (172283/1000000)⟩⟩, ⟨.polynomial 44, [53, 83, 5], ⟨56, false, (26267/40000)⟩⟩, ⟨.polynomial 23, [5, 78, 6], ⟨258, true, (5913/12500)⟩⟩, ⟨.polynomial 45, [27, 33], ⟨127, true, (95793/500000)⟩⟩, ⟨.polynomial 25, [20], ⟨123, true, (62153/200000)⟩⟩]
def state27 : List Endpoint := [⟨123, true, (62153/200000)⟩, ⟨127, true, (95793/500000)⟩, ⟨258, true, (5913/12500)⟩, ⟨56, false, (26267/40000)⟩, ⟨137, true, (172283/1000000)⟩, ⟨357, true, (55439/500000)⟩, ⟨36, true, (3859/25000)⟩, ⟨47, true, (120837/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 27, [18], ⟨135, false, (679843/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [63, 83, 91, 27, 17, 58], ⟨78, false, (623909/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [64, 84, 92, 28, 94, 2, 1], ⟨137, false, (442161/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [65, 85, 93, 29, 9, 36, 79], ⟨367, true, (105551/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [66, 86, 94, 30, 93, 6], ⟨578, true, (9831/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [63, 77, 95, 12, 93, 16, 72], ⟨179, true, (47713/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,6, true⟩, [9, 36, 37, 96, 40, 38], ⟨267, false, (110759/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [64, 2, 29, 97, 66, 56], ⟨378, false, (128207/250000)⟩⟩]
def state28 : List Endpoint := [⟨378, false, (128207/250000)⟩, ⟨267, false, (110759/250000)⟩, ⟨179, true, (47713/500000)⟩, ⟨578, true, (9831/62500)⟩, ⟨367, true, (105551/1000000)⟩, ⟨137, false, (442161/1000000)⟩, ⟨78, false, (623909/1000000)⟩, ⟨135, false, (679843/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,2, true⟩, [6, 73, 95, 39, 53, 69], ⟨26, false, (477201/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [7, 74, 96, 40, 104, 36, 95], ⟨236, true, (62753/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, false⟩, [8, 75, 97, 41, 33, 92, 61], ⟨256, false, (524411/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [9, 76, 98, 42, 100, 6], ⟨568, true, (63447/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [68, 91, 96, 2, 13, 16, 82], ⟨167, true, (118063/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [66, 82, 94, 97, 39, 20, 35], ⟨67, true, (156787/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [67, 83, 95, 98, 96, 86, 9], ⟨567, true, (5103/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [65, 43, 91, 94, 110, 39, 38], ⟨26, true, (76201/500000)⟩⟩]
def state29 : List Endpoint := [⟨26, true, (76201/500000)⟩, ⟨567, true, (5103/50000)⟩, ⟨67, true, (156787/1000000)⟩, ⟨167, true, (118063/1000000)⟩, ⟨568, true, (63447/500000)⟩, ⟨256, false, (524411/1000000)⟩, ⟨236, true, (62753/500000)⟩, ⟨26, false, (477201/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨26, true, (76201/500000)⟩, ⟨567, true, (5103/50000)⟩, ⟨67, true, (156787/1000000)⟩, ⟨167, true, (118063/1000000)⟩, ⟨568, true, (63447/500000)⟩, ⟨256, false, (524411/1000000)⟩, ⟨236, true, (62753/500000)⟩, ⟨26, false, (477201/1000000)⟩, ⟨378, false, (128207/250000)⟩, ⟨267, false, (110759/250000)⟩, ⟨179, true, (47713/500000)⟩, ⟨578, true, (9831/62500)⟩, ⟨367, true, (105551/1000000)⟩, ⟨137, false, (442161/1000000)⟩, ⟨78, false, (623909/1000000)⟩, ⟨135, false, (679843/1000000)⟩, ⟨123, true, (62153/200000)⟩, ⟨127, true, (95793/500000)⟩, ⟨357, true, (55439/500000)⟩, ⟨256, true, (12661/50000)⟩, ⟨38, true, (24401/200000)⟩, ⟨235, true, (40063/125000)⟩, ⟨18, true, (27463/250000)⟩, ⟨345, true, (320157/1000000)⟩, ⟨125, true, (93483/250000)⟩, ⟨234, true, (62153/200000)⟩, ⟨25, true, (68207/200000)⟩, ⟨456, true, (134157/1000000)⟩, ⟨278, false, (690287/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (143786283/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 24, 26, 30, 31, 34, 36, 37, 39, 44, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [35, 27, 60, 63, 16, 69, 24], ⟨126, true, (169667/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [36, 28, 61, 64, 16, 34], ⟨156, false, (553151/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [10, 51, 60, 14, 25, 58, 57], ⟨456, true, (67097/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [36, 55, 57, 59, 28, 24, 19], ⟨237, true, (156169/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [2, 7, 5, 56, 30, 82, 4], ⟨27, true, (155927/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [36, 52, 55, 16, 80, 27, 77], ⟨17, true, (95213/1000000)⟩⟩, ⟨.polynomial 0, [1, 80, 72], ⟨25, true, (341927/1000000)⟩⟩, ⟨.polynomial 29, [9, 78, 56], ⟨78, true, (342787/1000000)⟩⟩]
def state30 : List Endpoint := [⟨78, true, (342787/1000000)⟩, ⟨25, true, (341927/1000000)⟩, ⟨17, true, (95213/1000000)⟩, ⟨27, true, (155927/1000000)⟩, ⟨237, true, (156169/500000)⟩, ⟨456, true, (67097/500000)⟩, ⟨156, false, (553151/1000000)⟩, ⟨126, true, (169667/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 30, [14, 76, 71], ⟨234, true, (155753/500000)⟩⟩, ⟨.polynomial 31, [75, 26, 61], ⟨125, true, (188793/500000)⟩⟩, ⟨.polynomial 32, [29, 75, 14], ⟨258, true, (236557/500000)⟩⟩, ⟨.polynomial 33, [74, 71, 8], ⟨345, true, (160097/500000)⟩⟩, ⟨.polynomial 35, [72, 70, 16], ⟨358, true, (156447/500000)⟩⟩, ⟨.polynomial 47, [25, 71, 62], ⟨378, true, (291551/1000000)⟩⟩, ⟨.polynomial 2, [93, 87, 7, 34, 58], ⟨28, true, (121231/1000000)⟩⟩, ⟨.polynomial 3, [93, 88, 0, 90, 61], ⟨18, true, (54939/500000)⟩⟩]
def state31 : List Endpoint := [⟨18, true, (54939/500000)⟩, ⟨28, true, (121231/1000000)⟩, ⟨378, true, (291551/1000000)⟩, ⟨358, true, (156447/500000)⟩, ⟨345, true, (160097/500000)⟩, ⟨258, true, (236557/500000)⟩, ⟨125, true, (188793/500000)⟩, ⟨234, true, (155753/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 36, [7, 77, 32, 4, 45], ⟨235, true, (160689/500000)⟩⟩, ⟨.polynomial 7, [91, 6, 90, 83, 63], ⟨578, true, (78653/500000)⟩⟩, ⟨.polynomial 38, [94, 72, 12, 82, 31], ⟨14, true, (110953/1000000)⟩⟩, ⟨.polynomial 39, [83, 29, 78, 73, 32], ⟨149, true, (111157/1000000)⟩⟩, ⟨.polynomial 48, [15, 6, 12, 16, 48], ⟨37, true, (1381/6250)⟩⟩, ⟨.polynomial 9, [6, 8, 94, 91, 57], ⟨38, true, (12209/100000)⟩⟩, ⟨.polynomial 10, [95, 71, 93, 4, 36], ⟨568, true, (25379/200000)⟩⟩, ⟨.polynomial 40, [11, 22, 80, 29, 84, 91, 52], ⟨256, true, (31751/125000)⟩⟩]
def state32 : List Endpoint := [⟨256, true, (31751/125000)⟩, ⟨568, true, (25379/200000)⟩, ⟨38, true, (12209/100000)⟩, ⟨37, true, (1381/6250)⟩, ⟨149, true, (111157/1000000)⟩, ⟨14, true, (110953/1000000)⟩, ⟨578, true, (78653/500000)⟩, ⟨235, true, (160689/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 41, [5, 42, 78, 101, 18, 12, 39], ⟨47, true, (60499/500000)⟩⟩, ⟨.polynomial 42, [18, 83, 98, 31, 10, 85, 61], ⟨36, true, (155093/1000000)⟩⟩, ⟨.polynomial 43, [17, 78, 90, 92, 42, 82, 65], ⟨357, true, (55529/500000)⟩⟩, ⟨.polynomial 46, [18, 79, 15, 44, 10, 81, 67], ⟨137, true, (174207/1000000)⟩⟩, ⟨.polynomial 49, [7, 102, 1], ⟨35, true, (212509/500000)⟩⟩, ⟨.polynomial 44, [70, 100, 6], ⟨56, false, (3283/5000)⟩⟩, ⟨.polynomial 23, [6, 95, 7], ⟨258, true, (473903/1000000)⟩⟩, ⟨.polynomial 45, [30, 40], ⟨127, true, (24047/125000)⟩⟩]
def state33 : List Endpoint := [⟨127, true, (24047/125000)⟩, ⟨258, true, (473903/1000000)⟩, ⟨56, false, (3283/5000)⟩, ⟨35, true, (212509/500000)⟩, ⟨137, true, (174207/1000000)⟩, ⟨357, true, (55529/500000)⟩, ⟨36, true, (155093/1000000)⟩, ⟨47, true, (60499/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨127, true, (24047/125000)⟩, ⟨258, true, (473903/1000000)⟩, ⟨56, false, (3283/5000)⟩, ⟨35, true, (212509/500000)⟩, ⟨137, true, (174207/1000000)⟩, ⟨357, true, (55529/500000)⟩, ⟨36, true, (155093/1000000)⟩, ⟨47, true, (60499/500000)⟩, ⟨38, true, (12209/100000)⟩, ⟨149, true, (111157/1000000)⟩, ⟨235, true, (160689/500000)⟩, ⟨18, true, (54939/500000)⟩, ⟨28, true, (121231/1000000)⟩, ⟨345, true, (160097/500000)⟩, ⟨125, true, (188793/500000)⟩, ⟨234, true, (155753/500000)⟩, ⟨78, true, (342787/1000000)⟩, ⟨25, true, (341927/1000000)⟩, ⟨27, true, (155927/1000000)⟩, ⟨237, true, (156169/500000)⟩, ⟨456, true, (67097/500000)⟩, ⟨567, true, (5103/50000)⟩, ⟨67, true, (156787/1000000)⟩, ⟨256, false, (524411/1000000)⟩, ⟨236, true, (62753/500000)⟩, ⟨26, false, (477201/1000000)⟩, ⟨278, false, (690287/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (143786283/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 15, 16, 17, 20, 22, 23, 24, 25, 27, 28, 29, 33, 34, 37, 38, 39, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 25, [15], ⟨123, true, (155753/500000)⟩⟩, ⟨.polynomial 27, [14], ⟨135, false, (339903/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [46, 66, 74, 20, 14, 41], ⟨78, false, (311941/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [47, 67, 75, 21, 77, 2, 1], ⟨137, false, (221017/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [48, 68, 76, 22, 10, 28, 62], ⟨367, true, (423/4000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [49, 69, 77, 23, 76, 6], ⟨578, true, (157413/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [46, 60, 78, 13, 76, 15, 55], ⟨179, true, (95447/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,6, true⟩, [9, 28, 29, 79, 32, 30], ⟨267, false, (110699/250000)⟩⟩]
def state34 : List Endpoint := [⟨267, false, (110699/250000)⟩, ⟨179, true, (95447/1000000)⟩, ⟨578, true, (157413/1000000)⟩, ⟨367, true, (423/4000)⟩, ⟨137, false, (221017/500000)⟩, ⟨78, false, (311941/500000)⟩, ⟨135, false, (339903/500000)⟩, ⟨123, true, (155753/500000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [47, 2, 24, 80, 49, 40], ⟨378, false, (512827/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,2, true⟩, [6, 56, 78, 31, 37, 52], ⟨26, false, (477197/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [7, 57, 79, 32, 86, 29, 78], ⟨236, true, (25139/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, false⟩, [8, 58, 80, 33, 28, 75, 45], ⟨256, false, (104853/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [9, 59, 81, 34, 83, 6], ⟨568, true, (126917/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [49, 64, 76, 79, 31, 20, 29], ⟨67, true, (39293/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [50, 65, 77, 80, 78, 68, 8], ⟨567, true, (25519/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [48, 35, 73, 76, 14, 82, 29], ⟨126, true, (170213/500000)⟩⟩]
def state35 : List Endpoint := [⟨126, true, (170213/500000)⟩, ⟨567, true, (25519/250000)⟩, ⟨67, true, (39293/250000)⟩, ⟨568, true, (126917/1000000)⟩, ⟨256, false, (104853/200000)⟩, ⟨236, true, (25139/200000)⟩, ⟨26, false, (477197/1000000)⟩, ⟨378, false, (512827/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [14, 66, 20, 21, 92, 33, 91], ⟨27, true, (15679/100000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [8, 64, 73, 12, 30, 71, 70], ⟨456, true, (134201/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [49, 68, 70, 72, 33, 28, 17], ⟨237, true, (313101/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [48, 64, 67, 13, 92, 30, 89], ⟨17, true, (95217/1000000)⟩⟩, ⟨.polynomial 0, [3, 92, 84], ⟨25, true, (34279/100000)⟩⟩, ⟨.polynomial 50, [60, 90, 8], ⟨56, false, (328289/500000)⟩⟩, ⟨.polynomial 29, [8, 91, 69], ⟨78, true, (85793/250000)⟩⟩, ⟨.polynomial 30, [12, 89, 84], ⟨234, true, (62339/200000)⟩⟩]
def state36 : List Endpoint := [⟨234, true, (62339/200000)⟩, ⟨78, true, (85793/250000)⟩, ⟨56, false, (328289/500000)⟩, ⟨25, true, (34279/100000)⟩, ⟨17, true, (95217/1000000)⟩, ⟨237, true, (313101/1000000)⟩, ⟨456, true, (134201/1000000)⟩, ⟨27, true, (15679/100000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 31, [88, 24, 74], ⟨125, true, (47297/125000)⟩⟩, ⟨.polynomial 33, [86, 83, 7], ⟨345, true, (320201/1000000)⟩⟩, ⟨.polynomial 35, [84, 82, 13], ⟨358, true, (312917/1000000)⟩⟩, ⟨.polynomial 47, [22, 83, 74], ⟨378, true, (1167/4000)⟩⟩, ⟨.polynomial 2, [104, 99, 7, 36, 70], ⟨28, true, (24277/200000)⟩⟩, ⟨.polynomial 3, [104, 100, 0, 102, 73], ⟨18, true, (109899/1000000)⟩⟩, ⟨.polynomial 36, [6, 89, 29, 4, 57], ⟨235, true, (321821/1000000)⟩⟩, ⟨.polynomial 38, [105, 83, 11, 93, 27], ⟨14, true, (27747/250000)⟩⟩]
def state37 : List Endpoint := [⟨14, true, (27747/250000)⟩, ⟨235, true, (321821/1000000)⟩, ⟨18, true, (109899/1000000)⟩, ⟨28, true, (24277/200000)⟩, ⟨378, true, (1167/4000)⟩, ⟨358, true, (312917/1000000)⟩, ⟨345, true, (320201/1000000)⟩, ⟨125, true, (47297/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 39, [94, 25, 89, 84, 28], ⟨149, true, (111209/1000000)⟩⟩, ⟨.polynomial 48, [16, 5, 10, 14, 59], ⟨37, true, (221923/1000000)⟩⟩, ⟨.polynomial 9, [5, 7, 105, 102, 68], ⟨38, true, (122151/1000000)⟩⟩, ⟨.polynomial 40, [9, 19, 90, 24, 94, 101, 62], ⟨256, true, (254569/1000000)⟩⟩, ⟨.polynomial 41, [4, 41, 88, 39, 16, 10, 34], ⟨47, true, (30281/250000)⟩⟩, ⟨.polynomial 42, [16, 93, 108, 26, 8, 95, 71], ⟨36, true, (77681/500000)⟩⟩, ⟨.polynomial 43, [14, 88, 100, 102, 37, 92, 75], ⟨357, true, (111157/1000000)⟩⟩, ⟨.polynomial 46, [15, 89, 13, 39, 8, 91, 77], ⟨137, true, (8733/50000)⟩⟩]
def state38 : List Endpoint := [⟨137, true, (8733/50000)⟩, ⟨357, true, (111157/1000000)⟩, ⟨36, true, (77681/500000)⟩, ⟨47, true, (30281/250000)⟩, ⟨256, true, (254569/1000000)⟩, ⟨38, true, (122151/1000000)⟩, ⟨37, true, (221923/1000000)⟩, ⟨149, true, (111209/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨137, true, (8733/50000)⟩, ⟨357, true, (111157/1000000)⟩, ⟨36, true, (77681/500000)⟩, ⟨47, true, (30281/250000)⟩, ⟨256, true, (254569/1000000)⟩, ⟨38, true, (122151/1000000)⟩, ⟨37, true, (221923/1000000)⟩, ⟨149, true, (111209/1000000)⟩, ⟨235, true, (321821/1000000)⟩, ⟨18, true, (109899/1000000)⟩, ⟨28, true, (24277/200000)⟩, ⟨345, true, (320201/1000000)⟩, ⟨125, true, (47297/125000)⟩, ⟨234, true, (62339/200000)⟩, ⟨78, true, (85793/250000)⟩, ⟨56, false, (328289/500000)⟩, ⟨25, true, (34279/100000)⟩, ⟨237, true, (313101/1000000)⟩, ⟨456, true, (134201/1000000)⟩, ⟨27, true, (15679/100000)⟩, ⟨126, true, (170213/500000)⟩, ⟨567, true, (25519/250000)⟩, ⟨67, true, (39293/250000)⟩, ⟨568, true, (126917/1000000)⟩, ⟨256, false, (104853/200000)⟩, ⟨236, true, (25139/200000)⟩, ⟨26, false, (477197/1000000)⟩, ⟨267, false, (110699/250000)⟩, ⟨278, false, (690287/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (143786283/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 49, [6, 74, 1], ⟨35, true, (2663/6250)⟩⟩, ⟨.polynomial 23, [5, 66, 24], ⟨258, true, (237243/500000)⟩⟩, ⟨.polynomial 45, [22, 29], ⟨127, true, (7723/40000)⟩⟩, ⟨.polynomial 25, [16], ⟨123, true, (62339/200000)⟩⟩, ⟨.polynomial 27, [15], ⟨135, false, (679799/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [51, 71, 79, 24, 15, 46], ⟨78, false, (311931/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [52, 72, 80, 25, 82, 2, 1], ⟨137, false, (442003/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [53, 73, 81, 26, 9, 32, 67], ⟨367, true, (26453/250000)⟩⟩]
def state39 : List Endpoint := [⟨367, true, (26453/250000)⟩, ⟨137, false, (442003/1000000)⟩, ⟨78, false, (311931/500000)⟩, ⟨135, false, (679799/1000000)⟩, ⟨123, true, (62339/200000)⟩, ⟨127, true, (7723/40000)⟩, ⟨258, true, (237243/500000)⟩, ⟨35, true, (2663/6250)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [54, 74, 82, 27, 81, 6], ⟨578, true, (157491/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [51, 65, 83, 12, 81, 16, 60], ⟨179, true, (47727/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,6, true⟩, [25, 31, 32, 84, 36, 34], ⟨267, false, (442689/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [52, 2, 25, 85, 54, 45], ⟨378, false, (256413/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,2, true⟩, [6, 61, 83, 34, 42, 57], ⟨26, false, (238597/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [7, 62, 84, 35, 91, 30, 83], ⟨236, true, (12581/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, false⟩, [8, 63, 85, 36, 30, 80, 50], ⟨256, false, (262063/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [9, 64, 86, 37, 88, 6], ⟨568, true, (31733/250000)⟩⟩]
def state40 : List Endpoint := [⟨568, true, (31733/250000)⟩, ⟨256, false, (262063/500000)⟩, ⟨236, true, (12581/100000)⟩, ⟨26, false, (238597/500000)⟩, ⟨378, false, (256413/500000)⟩, ⟨267, false, (442689/1000000)⟩, ⟨179, true, (47727/500000)⟩, ⟨578, true, (157491/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [54, 69, 81, 84, 35, 19, 30], ⟨67, true, (78719/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [55, 70, 82, 85, 83, 73, 8], ⟨567, true, (102087/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [53, 36, 78, 81, 14, 87, 30], ⟨126, true, (170341/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [14, 71, 19, 20, 97, 35, 96], ⟨27, true, (78589/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [8, 69, 78, 12, 31, 76, 75], ⟨456, true, (67101/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [54, 73, 75, 77, 34, 29, 17], ⟨237, true, (313331/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [53, 69, 72, 13, 97, 31, 94], ⟨17, true, (95219/1000000)⟩⟩, ⟨.polynomial 0, [3, 97, 89], ⟨25, true, (171589/500000)⟩⟩]
def state41 : List Endpoint := [⟨25, true, (171589/500000)⟩, ⟨17, true, (95219/1000000)⟩, ⟨237, true, (313331/1000000)⟩, ⟨456, true, (67101/500000)⟩, ⟨27, true, (78589/500000)⟩, ⟨126, true, (170341/500000)⟩, ⟨567, true, (102087/1000000)⟩, ⟨67, true, (78719/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 29, [7, 95, 73], ⟨78, true, (171719/500000)⟩⟩, ⟨.polynomial 30, [11, 93, 88], ⟨234, true, (31181/100000)⟩⟩, ⟨.polynomial 31, [92, 23, 78], ⟨125, true, (15163/40000)⟩⟩, ⟨.polynomial 32, [31, 92, 11], ⟨258, true, (474501/1000000)⟩⟩, ⟨.polynomial 33, [91, 88, 7], ⟨345, true, (160101/500000)⟩⟩, ⟨.polynomial 35, [89, 87, 13], ⟨358, true, (78233/250000)⟩⟩, ⟨.polynomial 47, [22, 88, 79], ⟨378, true, (72953/250000)⟩⟩, ⟨.polynomial 2, [109, 104, 7, 36, 75], ⟨28, true, (60731/500000)⟩⟩]
def state42 : List Endpoint := [⟨28, true, (60731/500000)⟩, ⟨378, true, (72953/250000)⟩, ⟨358, true, (78233/250000)⟩, ⟨345, true, (160101/500000)⟩, ⟨258, true, (474501/1000000)⟩, ⟨125, true, (15163/40000)⟩, ⟨234, true, (31181/100000)⟩, ⟨78, true, (171719/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨28, true, (60731/500000)⟩, ⟨378, true, (72953/250000)⟩, ⟨358, true, (78233/250000)⟩, ⟨345, true, (160101/500000)⟩, ⟨258, true, (474501/1000000)⟩, ⟨125, true, (15163/40000)⟩, ⟨234, true, (31181/100000)⟩, ⟨78, true, (171719/500000)⟩, ⟨25, true, (171589/500000)⟩, ⟨17, true, (95219/1000000)⟩, ⟨237, true, (313331/1000000)⟩, ⟨456, true, (67101/500000)⟩, ⟨27, true, (78589/500000)⟩, ⟨126, true, (170341/500000)⟩, ⟨567, true, (102087/1000000)⟩, ⟨67, true, (78719/500000)⟩, ⟨256, false, (262063/500000)⟩, ⟨236, true, (12581/100000)⟩, ⟨26, false, (238597/500000)⟩, ⟨267, false, (442689/1000000)⟩, ⟨179, true, (47727/500000)⟩, ⟨137, false, (442003/1000000)⟩, ⟨78, false, (311931/500000)⟩, ⟨135, false, (679799/1000000)⟩, ⟨123, true, (62339/200000)⟩, ⟨127, true, (7723/40000)⟩, ⟨35, true, (2663/6250)⟩, ⟨357, true, (111157/1000000)⟩, ⟨278, false, (690287/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨27, false, (63/125)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (143786283/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 25, 26, 27, 28, 29, 31, 33, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 3, [74, 70, 0, 72, 44], ⟨18, true, (10991/100000)⟩⟩, ⟨.polynomial 36, [7, 59, 25, 4, 30], ⟨235, true, (321973/1000000)⟩⟩, ⟨.polynomial 7, [73, 6, 72, 65, 46], ⟨578, true, (157493/1000000)⟩⟩, ⟨.polynomial 38, [76, 55, 12, 64, 24], ⟨14, true, (55499/500000)⟩⟩, ⟨.polynomial 39, [65, 24, 60, 56, 25], ⟨149, true, (13903/125000)⟩⟩, ⟨.polynomial 48, [17, 6, 12, 15, 33], ⟨37, true, (3474/15625)⟩⟩, ⟨.polynomial 9, [6, 8, 76, 73, 41], ⟨38, true, (61091/500000)⟩⟩, ⟨.polynomial 10, [77, 54, 75, 4, 29], ⟨568, true, (126933/1000000)⟩⟩]
def state43 : List Endpoint := [⟨568, true, (126933/1000000)⟩, ⟨38, true, (61091/500000)⟩, ⟨37, true, (3474/15625)⟩, ⟨149, true, (13903/125000)⟩, ⟨14, true, (55499/500000)⟩, ⟨578, true, (157493/1000000)⟩, ⟨235, true, (321973/1000000)⟩, ⟨18, true, (10991/100000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 40, [11, 21, 62, 25, 66, 73, 37], ⟨256, true, (31841/125000)⟩⟩, ⟨.polynomial 41, [5, 36, 61, 35, 18, 12, 32], ⟨47, true, (12129/100000)⟩⟩, ⟨.polynomial 43, [16, 60, 71, 73, 34, 63, 48], ⟨357, true, (111189/1000000)⟩⟩, ⟨.polynomial 46, [17, 61, 14, 36, 9, 63, 50], ⟨137, true, (175021/1000000)⟩⟩, ⟨.polynomial 49, [6, 83, 1], ⟨35, true, (17061/40000)⟩⟩, ⟨.polynomial 44, [53, 81, 5], ⟨56, false, (328281/500000)⟩⟩, ⟨.polynomial 23, [5, 76, 6], ⟨258, true, (474661/1000000)⟩⟩, ⟨.polynomial 45, [28, 34], ⟨127, true, (24157/125000)⟩⟩]
def state44 : List Endpoint := [⟨127, true, (24157/125000)⟩, ⟨258, true, (474661/1000000)⟩, ⟨56, false, (328281/500000)⟩, ⟨35, true, (17061/40000)⟩, ⟨137, true, (175021/1000000)⟩, ⟨357, true, (111189/1000000)⟩, ⟨47, true, (12129/100000)⟩, ⟨256, true, (31841/125000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 25, [22], ⟨123, true, (31181/100000)⟩⟩, ⟨.polynomial 27, [20], ⟨135, false, (339899/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [62, 81, 89, 30, 18, 58], ⟨78, false, (623851/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [63, 82, 90, 31, 92, 2, 1], ⟨137, false, (441987/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [64, 83, 91, 32, 90, 5], ⟨578, true, (31503/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [62, 74, 92, 11, 90, 16, 70], ⟨179, true, (2983/31250)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,6, true⟩, [8, 36, 37, 93, 40, 38], ⟨267, false, (110647/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,2, true⟩, [4, 70, 91, 38, 53, 66], ⟨26, false, (59649/125000)⟩⟩]
def state45 : List Endpoint := [⟨26, false, (59649/125000)⟩, ⟨267, false, (110647/250000)⟩, ⟨179, true, (2983/31250)⟩, ⟨578, true, (31503/200000)⟩, ⟨137, false, (441987/1000000)⟩, ⟨78, false, (623851/1000000)⟩, ⟨135, false, (339899/500000)⟩, ⟨123, true, (31181/100000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [5, 71, 92, 39, 99, 34, 91], ⟨236, true, (25169/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, false⟩, [6, 72, 93, 40, 33, 88, 60], ⟨256, false, (524063/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [7, 73, 94, 41, 96, 5], ⟨568, true, (63469/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [64, 78, 89, 92, 39, 17, 34], ⟨67, true, (3153/20000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [65, 79, 90, 93, 91, 81, 7], ⟨567, true, (10209/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [63, 40, 86, 89, 12, 95, 34], ⟨126, true, (340873/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [64, 41, 87, 90, 12, 63], ⟨156, false, (553121/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 81, 19, 20, 106, 39, 105], ⟨27, true, (15741/100000)⟩⟩]
def state46 : List Endpoint := [⟨27, true, (15741/100000)⟩, ⟨156, false, (553121/1000000)⟩, ⟨126, true, (340873/1000000)⟩, ⟨567, true, (10209/100000)⟩, ⟨67, true, (3153/20000)⟩, ⟨568, true, (63469/500000)⟩, ⟨256, false, (524063/1000000)⟩, ⟨236, true, (25169/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨27, true, (15741/100000)⟩, ⟨156, false, (553121/1000000)⟩, ⟨126, true, (340873/1000000)⟩, ⟨567, true, (10209/100000)⟩, ⟨67, true, (3153/20000)⟩, ⟨568, true, (63469/500000)⟩, ⟨256, false, (524063/1000000)⟩, ⟨236, true, (25169/200000)⟩, ⟨26, false, (59649/125000)⟩, ⟨267, false, (110647/250000)⟩, ⟨179, true, (2983/31250)⟩, ⟨578, true, (31503/200000)⟩, ⟨137, false, (441987/1000000)⟩, ⟨135, false, (339899/500000)⟩, ⟨123, true, (31181/100000)⟩, ⟨127, true, (24157/125000)⟩, ⟨35, true, (17061/40000)⟩, ⟨357, true, (111189/1000000)⟩, ⟨38, true, (61091/500000)⟩, ⟨235, true, (321973/1000000)⟩, ⟨18, true, (10991/100000)⟩, ⟨345, true, (160101/500000)⟩, ⟨234, true, (31181/100000)⟩, ⟨456, true, (67101/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 19, 21, 25, 30, 31, 35, 38, 43, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [27, 43, 45, 46, 22, 19, 14], ⟨237, true, (78363/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [26, 39, 42, 12, 66, 21, 63], ⟨17, true, (95221/1000000)⟩⟩, ⟨.polynomial 0, [2, 66, 58], ⟨25, true, (34341/100000)⟩⟩, ⟨.polynomial 50, [37, 64, 8], ⟨56, false, (656557/1000000)⟩⟩, ⟨.polynomial 29, [8, 65, 44], ⟨78, true, (6873/20000)⟩⟩, ⟨.polynomial 30, [12, 63, 58], ⟨234, true, (62369/200000)⟩⟩, ⟨.polynomial 31, [62, 21, 49], ⟨125, true, (47407/125000)⟩⟩, ⟨.polynomial 35, [57, 55, 12], ⟨358, true, (156469/500000)⟩⟩]
def state47 : List Endpoint := [⟨358, true, (156469/500000)⟩, ⟨125, true, (47407/125000)⟩, ⟨234, true, (62369/200000)⟩, ⟨78, true, (6873/20000)⟩, ⟨56, false, (656557/1000000)⟩, ⟨25, true, (34341/100000)⟩, ⟨17, true, (95221/1000000)⟩, ⟨237, true, (78363/250000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 2, [76, 71, 5, 26, 44], ⟨28, true, (121507/1000000)⟩⟩, ⟨.polynomial 36, [3, 60, 23, 30, 33], ⟨235, true, (64409/200000)⟩⟩, ⟨.polynomial 38, [76, 55, 8, 64, 22], ⟨14, true, (27751/250000)⟩⟩, ⟨.polynomial 39, [65, 21, 60, 56, 23], ⟨149, true, (11123/100000)⟩⟩, ⟨.polynomial 9, [3, 4, 75, 72, 41], ⟨38, true, (611/5000)⟩⟩, ⟨.polynomial 40, [34, 15, 60, 20, 64, 71, 37], ⟨256, true, (127413/500000)⟩⟩, ⟨.polynomial 41, [3, 31, 59, 30, 12, 35, 27], ⟨47, true, (60679/500000)⟩⟩, ⟨.polynomial 43, [9, 58, 69, 71, 29, 61, 47], ⟨357, true, (22241/200000)⟩⟩]
def state48 : List Endpoint := [⟨357, true, (22241/200000)⟩, ⟨47, true, (60679/500000)⟩, ⟨256, true, (127413/500000)⟩, ⟨38, true, (611/5000)⟩, ⟨149, true, (11123/100000)⟩, ⟨14, true, (27751/250000)⟩, ⟨235, true, (64409/200000)⟩, ⟨28, true, (121507/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 46, [10, 59, 37, 31, 6, 61, 49], ⟨137, true, (175119/1000000)⟩⟩, ⟨.polynomial 23, [3, 72, 22], ⟨258, true, (118691/250000)⟩⟩, ⟨.polynomial 45, [20, 27], ⟨127, true, (96699/500000)⟩⟩, ⟨.polynomial 25, [13], ⟨123, true, (62369/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [57, 76, 84, 20, 11, 54], ⟨78, false, (124769/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [58, 77, 85, 21, 87, 1, 34], ⟨137, false, (441983/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [59, 78, 86, 22, 85, 4], ⟨578, true, (157529/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [58, 69, 87, 8, 85, 11, 65], ⟨179, true, (95457/1000000)⟩⟩]
def state49 : List Endpoint := [⟨179, true, (95457/1000000)⟩, ⟨578, true, (157529/1000000)⟩, ⟨137, false, (441983/1000000)⟩, ⟨78, false, (124769/200000)⟩, ⟨123, true, (62369/200000)⟩, ⟨127, true, (96699/500000)⟩, ⟨258, true, (118691/250000)⟩, ⟨137, true, (175119/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 2,6, true⟩, [20, 27, 28, 88, 32, 30], ⟨267, false, (442543/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [4, 65, 86, 29, 93, 24, 85], ⟨236, true, (125863/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [5, 66, 87, 30, 89, 3], ⟨568, true, (63471/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [58, 71, 82, 85, 27, 12, 22], ⟨67, true, (157761/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [59, 72, 83, 86, 84, 74, 5], ⟨567, true, (25523/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [59, 72, 10, 85, 23, 50, 83], ⟨347, true, (81561/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [58, 53, 80, 83, 10, 89, 23], ⟨126, true, (170463/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [44, 74, 14, 15, 99, 28, 98], ⟨27, true, (78753/500000)⟩⟩]
def state50 : List Endpoint := [⟨27, true, (78753/500000)⟩, ⟨126, true, (170463/500000)⟩, ⟨347, true, (81561/250000)⟩, ⟨567, true, (25523/250000)⟩, ⟨67, true, (157761/1000000)⟩, ⟨568, true, (63471/500000)⟩, ⟨236, true, (125863/1000000)⟩, ⟨267, false, (442543/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨27, true, (78753/500000)⟩, ⟨126, true, (170463/500000)⟩, ⟨347, true, (81561/250000)⟩, ⟨567, true, (25523/250000)⟩, ⟨67, true, (157761/1000000)⟩, ⟨568, true, (63471/500000)⟩, ⟨236, true, (125863/1000000)⟩, ⟨267, false, (442543/1000000)⟩, ⟨179, true, (95457/1000000)⟩, ⟨137, false, (441983/1000000)⟩, ⟨123, true, (62369/200000)⟩, ⟨127, true, (96699/500000)⟩, ⟨137, true, (175119/1000000)⟩, ⟨38, true, (611/5000)⟩, ⟨235, true, (64409/200000)⟩, ⟨234, true, (62369/200000)⟩, ⟨156, false, (553121/1000000)⟩, ⟨345, true, (160101/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 15, 19, 22, 26, 33, 53, 56, 58, 59, 62, 63, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 99, 100] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [20, 31, 33, 34, 15, 14, 10], ⟨237, true, (313493/1000000)⟩⟩, ⟨.polynomial 0, [1, 52, 45], ⟨25, true, (171753/500000)⟩⟩, ⟨.polynomial 30, [8, 48, 43], ⟨234, true, (311863/1000000)⟩⟩, ⟨.polynomial 31, [47, 14, 34], ⟨125, true, (189699/500000)⟩⟩, ⟨.polynomial 35, [42, 40, 9], ⟨358, true, (156471/500000)⟩⟩, ⟨.polynomial 51, [8, 34, 32], ⟨569, true, (72023/250000)⟩⟩, ⟨.polynomial 2, [60, 56, 4, 19, 30], ⟨28, true, (121527/1000000)⟩⟩, ⟨.polynomial 3, [60, 57, 0, 59, 32], ⟨18, true, (54959/500000)⟩⟩]
def state51 : List Endpoint := [⟨18, true, (54959/500000)⟩, ⟨28, true, (121527/1000000)⟩, ⟨569, true, (72023/250000)⟩, ⟨358, true, (156471/500000)⟩, ⟨125, true, (189699/500000)⟩, ⟨234, true, (311863/1000000)⟩, ⟨25, true, (171753/500000)⟩, ⟨237, true, (313493/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 36, [5, 47, 18, 25, 26], ⟨235, true, (322071/1000000)⟩⟩, ⟨.polynomial 39, [51, 17, 46, 42, 18], ⟨149, true, (1738/15625)⟩⟩, ⟨.polynomial 40, [27, 11, 45, 16, 49, 56, 28], ⟨256, true, (31857/125000)⟩⟩, ⟨.polynomial 52, [44, 17, 23, 57, 13, 12, 29], ⟨267, true, (193087/1000000)⟩⟩, ⟨.polynomial 53, [64, 38, 4, 41, 62, 20, 31], ⟨79, true, (25353/250000)⟩⟩, ⟨.polynomial 54, [9, 40, 14, 42, 2, 21, 29], ⟨279, true, (33019/200000)⟩⟩, ⟨.polynomial 23, [3, 57, 19], ⟨258, true, (237399/500000)⟩⟩, ⟨.polynomial 55, [59, 1, 44], ⟨259, true, (70219/200000)⟩⟩]
def state52 : List Endpoint := [⟨259, true, (70219/200000)⟩, ⟨258, true, (237399/500000)⟩, ⟨279, true, (33019/200000)⟩, ⟨79, true, (25353/250000)⟩, ⟨267, true, (193087/1000000)⟩, ⟨256, true, (31857/125000)⟩, ⟨149, true, (1738/15625)⟩, ⟨235, true, (322071/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 45, [17, 23], ⟨127, true, (193443/1000000)⟩⟩, ⟨.polynomial 25, [14], ⟨123, true, (311863/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [43, 62, 69, 18, 11, 41], ⟨78, false, (311921/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [44, 63, 70, 19, 69, 4], ⟨578, true, (157533/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [1, 48, 68, 24, 74, 19, 67], ⟨236, true, (12587/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [43, 53, 64, 67, 65, 55, 1], ⟨567, true, (102093/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [43, 53, 5, 66, 19, 39, 64], ⟨347, true, (20391/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [43, 54, 56, 57, 20, 14, 5], ⟨237, true, (39189/125000)⟩⟩]
def state53 : List Endpoint := [⟨237, true, (39189/125000)⟩, ⟨347, true, (20391/62500)⟩, ⟨567, true, (102093/1000000)⟩, ⟨236, true, (12587/100000)⟩, ⟨578, true, (157533/1000000)⟩, ⟨78, false, (311921/500000)⟩, ⟨123, true, (311863/1000000)⟩, ⟨127, true, (193443/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-311863/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-279/1000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-70219/200000),[])]
def factor3 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-156471/500000),[])]
def factor4 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-12587/100000),[])]
def factor5 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-72023/250000),[])]
def factor6 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-39189/125000),[])]
def factor7 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-20391/62500),[])]
def factor8 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-193087/1000000),[])]
def factor9 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-102093/1000000),[])]
def factor10 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-25353/250000),[])]
def factor16 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-33019/200000),[])]
def factor17 : Polynomial := [(1,[5]),(-1,[3])]
namespace CoordinateRelation18
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation18
def factor18 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation19
def rel : Relation := Relation.quad (3,4,5,7) [6] false
end CoordinateRelation19
def factor19 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[2, 3]), (1,[4, 9]), (-1,[2, 9]), (-1,[8])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (3,4,5,9) [6, 7] false
end CoordinateRelation20
def factor20 : Polynomial := [((32/125),[]), (-1,[3, 4]), (1,[2, 3]), (1,[4, 13]), (-1,[2, 13]), (-1,[12])]
namespace CoordinateRelation21
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation21
def factor21 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor22 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor23 : Polynomial := [((339899/500000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor24 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-1738/15625),[])]
def factor25 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4]),(-1,[3])]
def factor31 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
def factor32 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor36 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[2]),(-1,[4])]
def factor39 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
namespace CoordinateRelation42
def rel : Relation := Relation.quad (4,5,9,6) [7] false
end CoordinateRelation42
def factor42 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (-1,[6, 13]), (1,[3, 6]), (1,[7, 12]), (-1,[7])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state53, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨234, true, (311863/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((311863/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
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
  · have he := hb (⟨259, true, (70219/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((70219/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (156471/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((156471/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (12587/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((12587/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (72023/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((72023/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (39189/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((39189/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (20391/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((20391/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (193087/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((193087/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (102093/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((102093/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (25353/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((25353/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (33019/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((33019/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation18.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation18.rel.index facts true).getD [] = (CoordinateRelation18.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation18.rel.terms) hs (by decide +kernel) hr
    unfold factor18
    norm_num [CoordinateRelation18.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,4,5,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation19.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation19.rel.index facts true).getD [] = (CoordinateRelation19.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation19.rel.terms) hs (by decide +kernel) hr
    unfold factor19
    norm_num [CoordinateRelation19.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,4,5,9) [6, 7] false (by decide +kernel)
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
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (160101/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((160101/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (1738/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((1738/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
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
  · have he := p.projected_budgets.2.t4
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,5,9,6) [7] false (by decide +kernel)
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

def terminalBox : Box := [((66301/500000),(109867/200000)), ((25313/200000),(428011/1000000)), ((529671/1000000),(412723/500000)), ((270281/500000),(412723/500000)), ((265047/500000),(412723/500000)), ((270281/500000),(433699/500000)), ((58973/100000),(87303/100000)), ((202529/1000000),(76241/125000)), ((284249/1000000),(650361/1000000)), ((311547/500000),(220/251)), ((50401/62500),1), ((66301/500000),(233941/500000)), ((25313/200000),(391891/1000000)), ((708219/1000000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(259403/500000)), ((479313/1000000),(220/251)), ((441819/1000000),(220/251)), ((445337/1000000),(220/251)), ((23343/55000),(220/251)), ((58251/250000),(220/251)), ((4179/25000),(312569/500000)), ((7419/50000),(24643/31250)), ((258709/500000),(220/251)), ((773449/1000000),1), ((31/251),(553493/1000000)), ((31/251),(516207/1000000)), ((611627/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,false,(520687/1000000)⟩, ⟨0,2,true,(479313/1000000)⟩, ⟨1,3,true,(441819/1000000)⟩, ⟨2,4,true,(445337/1000000)⟩, ⟨3,10,true,(773449/1000000)⟩, ⟨4,7,true,(4179/25000)⟩, ⟨5,7,false,(312569/500000)⟩, ⟨6,1,false,(259403/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(259403/500000)), ((240597/500000),(220/251)), ((441819/1000000),(220/251)), ((445337/1000000),(220/251)), ((23343/55000),(220/251)), ((413127/1000000),(220/251)), ((183517/1000000),(312569/500000)), ((7419/50000),(369659/500000)), ((13/25),(220/251)), ((773449/1000000),1), ((31/251),(553493/1000000)), ((31/251),(516207/1000000)), ((611627/1000000),1)]
def cutGroup1 : List Cut := [⟨6,2,true,(240597/500000)⟩, ⟨7,8,false,(38599/50000)⟩, ⟨8,6,true,(5446/15625)⟩, ⟨9,8,false,(75391/100000)⟩, ⟨10,9,true,(13/25)⟩, ⟨11,7,true,(183517/1000000)⟩, ⟨12,6,true,(413127/1000000)⟩, ⟨13,8,false,(369659/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(31657/55000)), ((31/251),(470329/1000000)), ((240597/500000),(220/251)), ((529671/1000000),(220/251)), ((445337/1000000),(220/251)), ((441819/1000000),(220/251)), ((275889/500000),(220/251)), ((183517/1000000),(312569/500000)), ((222247/1000000),(140941/200000)), ((13/25),(220/251)), ((773449/1000000),1), ((31/251),(553493/1000000)), ((31/251),(220961/500000)), ((611627/1000000),1)]
def cutGroup2 : List Cut := [⟨14,6,true,(275889/500000)⟩, ⟨15,8,true,(171341/1000000)⟩, ⟨16,8,true,(222247/1000000)⟩, ⟨17,5,true,(441819/1000000)⟩, ⟨18,1,false,(470329/1000000)⟩, ⟨18,3,true,(529671/1000000)⟩, ⟨19,8,false,(140941/200000)⟩, ⟨20,12,false,(220961/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(31657/55000)), ((31/251),(470329/1000000)), ((240597/500000),(220/251)), ((529671/1000000),(220/251)), ((2373/5000),(107019/125000)), ((529671/1000000),(873063/1000000)), ((275889/500000),(220/251)), ((183517/1000000),(312569/500000)), ((222247/1000000),(140941/200000)), ((13/25),(220/251)), ((790619/1000000),1), ((31/251),(106659/200000)), ((31/251),(220961/500000)), ((22067/31250),1)]
def cutGroup3 : List Cut := [⟨21,5,true,(529671/1000000)⟩, ⟨22,11,false,(106659/200000)⟩, ⟨2,4,true,(2373/5000)⟩, ⟨3,10,true,(790619/1000000)⟩, ⟨23,4,false,(107019/125000)⟩, ⟨24,13,true,(640903/1000000)⟩, ⟨25,5,false,(873063/1000000)⟩, ⟨25,13,true,(22067/31250)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(31657/55000)), ((31/251),(470329/1000000)), ((240597/500000),(875927/1000000)), ((529671/1000000),(873063/1000000)), ((2373/5000),(107019/125000)), ((529671/1000000),(873063/1000000)), ((570139/1000000),(220/251)), ((192031/1000000),(307469/500000)), ((68409/250000),(140941/200000)), ((622671/1000000),(220/251)), ((790619/1000000),1), ((31/251),(106659/200000)), ((31/251),(220961/500000)), ((22067/31250),1)]
def cutGroup4 : List Cut := [⟨5,7,false,(307469/500000)⟩, ⟨10,9,true,(622671/1000000)⟩, ⟨26,8,true,(13589/50000)⟩, ⟨11,7,true,(192031/1000000)⟩, ⟨14,6,true,(570139/1000000)⟩, ⟨16,8,true,(68409/250000)⟩, ⟨17,3,false,(873063/1000000)⟩, ⟨27,2,false,(875927/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(282749/500000)), ((124073/1000000),(457663/1000000)), ((240597/500000),(875927/1000000)), ((265047/500000),(107019/125000)), ((529671/1000000),(107019/125000)), ((529671/1000000),(873063/1000000)), ((570139/1000000),(220/251)), ((192031/1000000),(307469/500000)), ((68409/250000),(340443/500000)), ((622671/1000000),(220/251)), ((790619/1000000),1), ((31/251),(106659/200000)), ((124073/1000000),(220961/500000)), ((22067/31250),1)]
def cutGroup5 : List Cut := [⟨28,12,true,(124073/1000000)⟩, ⟨29,1,true,(124073/1000000)⟩, ⟨30,3,false,(107019/125000)⟩, ⟨30,4,true,(529671/1000000)⟩, ⟨31,0,false,(282749/500000)⟩, ⟨18,1,false,(457663/1000000)⟩, ⟨18,3,true,(265047/500000)⟩, ⟨19,8,false,(340443/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((61847/500000),(282749/500000)), ((15513/125000),(457663/1000000)), ((97673/200000),(875927/1000000)), ((265047/500000),(107019/125000)), ((529671/1000000),(107019/125000)), ((265047/500000),(873063/1000000)), ((570139/1000000),(220/251)), ((192031/1000000),(307469/500000)), ((68409/250000),(340443/500000)), ((622671/1000000),(220/251)), ((790619/1000000),1), ((123699/1000000),(233941/500000)), ((15513/125000),(108049/250000)), ((22067/31250),1)]
def cutGroup6 : List Cut := [⟨20,12,false,(108049/250000)⟩, ⟨21,5,true,(265047/500000)⟩, ⟨32,0,true,(61847/500000)⟩, ⟨33,1,true,(15513/125000)⟩, ⟨22,11,false,(233941/500000)⟩, ⟨34,12,true,(15513/125000)⟩, ⟨35,11,true,(123699/1000000)⟩, ⟨0,2,true,(97673/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((61847/500000),(282749/500000)), ((15513/125000),(457663/1000000)), ((97673/200000),(412723/500000)), ((265047/500000),(107019/125000)), ((529671/1000000),(106187/125000)), ((265047/500000),(435897/500000)), ((570139/1000000),(87303/100000)), ((192031/1000000),(612313/1000000)), ((68409/250000),(340443/500000)), ((622671/1000000),(220/251)), ((50401/62500),1), ((123699/1000000),(233941/500000)), ((15513/125000),(108049/250000)), ((708219/1000000),1)]
def cutGroup7 : List Cut := [⟨36,2,false,(87303/100000)⟩, ⟨3,2,false,(412723/500000)⟩, ⟨3,10,true,(50401/62500)⟩, ⟨23,4,false,(106187/125000)⟩, ⟨25,5,false,(435897/500000)⟩, ⟨25,13,true,(708219/1000000)⟩, ⟨37,6,false,(87303/100000)⟩, ⟨5,7,false,(612313/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((66301/500000),(282749/500000)), ((15513/125000),(457663/1000000)), ((529671/1000000),(412723/500000)), ((265047/500000),(107019/125000)), ((529671/1000000),(412723/500000)), ((265047/500000),(435897/500000)), ((58973/100000),(87303/100000)), ((202529/1000000),(612313/1000000)), ((284249/1000000),(340443/500000)), ((311547/500000),(220/251)), ((50401/62500),1), ((66301/500000),(233941/500000)), ((15513/125000),(108049/250000)), ((708219/1000000),1)]
def cutGroup8 : List Cut := [⟨10,9,true,(311547/500000)⟩, ⟨26,8,true,(284249/1000000)⟩, ⟨11,7,true,(202529/1000000)⟩, ⟨14,6,true,(58973/100000)⟩, ⟨38,2,true,(529671/1000000)⟩, ⟨38,4,false,(412723/500000)⟩, ⟨39,0,true,(66301/500000)⟩, ⟨40,11,true,(66301/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((66301/500000),(109867/200000)), ((25313/200000),(428011/1000000)), ((529671/1000000),(412723/500000)), ((270281/500000),(412723/500000)), ((265047/500000),(412723/500000)), ((265047/500000),(433699/500000)), ((58973/100000),(87303/100000)), ((202529/1000000),(612313/1000000)), ((284249/1000000),(340443/500000)), ((311547/500000),(220/251)), ((50401/62500),1), ((66301/500000),(233941/500000)), ((25313/200000),(108049/250000)), ((708219/1000000),1)]
def cutGroup9 : List Cut := [⟨41,5,false,(433699/500000)⟩, ⟨28,12,true,(25313/200000)⟩, ⟨29,1,true,(25313/200000)⟩, ⟨30,3,false,(412723/500000)⟩, ⟨30,4,true,(265047/500000)⟩, ⟨31,0,false,(109867/200000)⟩, ⟨18,1,false,(428011/1000000)⟩, ⟨18,3,true,(270281/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨19,8,false,(650361/1000000)⟩, ⟨20,12,false,(391891/1000000)⟩, ⟨42,7,false,(76241/125000)⟩, ⟨21,5,true,(270281/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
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
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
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
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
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
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  exact coordinate_bounds p hbox hs hstate53


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,9,6) true, Bracket.fact (8,9,7) false, Bracket.fact (7,8,1) false, Bracket.fact (7,2,9) false, Bracket.fact (3,7,5) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (6,0,4) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (3,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-18844852037/500000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-24401990963/125000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-69952809957/1000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-82633371541/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-55933397437/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((2017193367/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-174103785897/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-70996107379/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-121847815941/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-13174832237/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((982482073/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb18 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (6,0,4) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .central false, .hull 4, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht11 (by rfl)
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

def seeds : List Endpoint := [⟨589, false, (82142440289/125000000000)⟩, ⟨158, false, (9952336877/12500000000)⟩, ⟨459, false, (23251501847/62500000000)⟩, ⟨145, false, (229719/500000)⟩, ⟨389, false, (164733760373/250000000000)⟩, ⟨359, false, (698881/1000000)⟩, ⟨358, false, (235136454677/500000000000)⟩, ⟨134, false, (26411788819/31250000000)⟩, ⟨345, false, (235050171137/500000000000)⟩, ⟨129, false, (5106073757/12500000000)⟩, ⟨127, false, (1425717722703/2510000000000)⟩, ⟨258, false, (409963123771/500000000000)⟩, ⟨125, false, (77274532413/100000000000)⟩, ⟨248, false, (30257709957/50000000000)⟩, ⟨124, false, (5388052157/6250000000)⟩, ⟨234, false, (288444262963/500000000000)⟩, ⟨58, false, (433699/500000)⟩, ⟨48, false, (173211/250000)⟩, ⟨45, false, (8139260647/12500000000)⟩, ⟨38, false, (506191708037/1000000000000)⟩, ⟨35, false, (412723/500000)⟩, ⟨34, false, (388624860253/500000000000)⟩, ⟨29, false, (5290267697/12500000000)⟩, ⟨28, false, (107805180211/200000000000)⟩, ⟨25, false, (25853438229/40000000000)⟩, ⟨24, false, (667513545221/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (264949828863/500000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (270281/500000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (121847815941/1000000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (172348721649/500000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (270281/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (49500972721/500000000000)⟩, ⟨35, true, (264863545323/500000000000)⟩, ⟨34, true, (8717164529/25000000000)⟩, ⟨27, true, (49885552939/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (82142440289/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((82142440289/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (9952336877/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((9952336877/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (23251501847/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((23251501847/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (229719/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((229719/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (164733760373/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((164733760373/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (698881/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((698881/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (235136454677/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((235136454677/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (26411788819/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((26411788819/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (235050171137/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((235050171137/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (5106073757/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((5106073757/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (1425717722703/2510000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((1425717722703/2510000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (409963123771/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((409963123771/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (77274532413/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((77274532413/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (30257709957/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((30257709957/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (5388052157/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((5388052157/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (288444262963/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((288444262963/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (433699/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((433699/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (173211/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((173211/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (8139260647/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((8139260647/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (506191708037/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((506191708037/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (412723/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((412723/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (388624860253/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((388624860253/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (5290267697/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((5290267697/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (107805180211/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((107805180211/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (25853438229/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((25853438229/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (667513545221/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((667513545221/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (264949828863/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-264949828863/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (270281/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-270281/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,6,9) true (121847815941/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
              [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-121847815941/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (172348721649/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-172348721649/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (270281/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-270281/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (49500972721/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-49500972721/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (264863545323/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-264863545323/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (8717164529/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-8717164529/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (49885552939/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-49885552939/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [[(1,[25, 18]), (-1,[12, 58]), (-1,[28, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,4,5⟩
def clause : Clause := [[(-1,[23, 345]), (1,[34, 235]), (-1,[35, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,5,6⟩
def clause : Clause := [[(-1,[234, 356]), (-1,[235, 346]), (1,[236, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(1,[345, 136]), (-1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,2,3,8⟩
def clause : Clause := [[(-1,[25, 358]), (1,[35, 258]), (-1,[58, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,0,2,5,9⟩
def clause : Clause := [[(-1,[12, 159]), (1,[15, 129]), (-1,[19, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,2,4,7,9⟩
def clause : Clause := [[(-1,[124, 179]), (1,[127, 149]), (-1,[129, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(1,[67, 358]), (-1,[678, 35]), (-1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [[(-1,[25, 468]), (1,[258, 46]), (-1,[58, 246]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (1,[134, 256]), (-1,[124, 356]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 5 8 0 4 1 7
def clause : Clause := [[(-1,[14, 578]), (-1,[147, 58]), (-1,[17, 458]), (1,[47, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 8 9 3 4 5 6
def clause : Clause := [[(-1,[345, 689]), (1,[456, 389]), (-1,[356, 489]), (-1,[346, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,5,8) 6
def clause : Clause := [[(1,[358]), (-1,[356]), (-1,[568]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨0,2,5,1,9⟩
def clause : Clause := [[(-1,[25, 19]), (-1,[12, 59]), (1,[29, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(1,[25, 457]), (-1,[45, 257]), (-1,[57, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [[(-1,[134, 179]), (1,[137, 149]), (-1,[139, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(1,[236, 146]), (-1,[246, 136]), (-1,[126, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (-1,[135, 246]), (1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 7 8 3 4 5 6
def clause : Clause := [[(-1,[345, 678]), (1,[456, 378]), (-1,[356, 478]), (-1,[346, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 7 9 2 5 1 6
def clause : Clause := [[(-1,[125, 679]), (1,[156, 279]), (-1,[126, 579]), (-1,[256, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.supportPent (2,1,9,7,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨5,0,1,6,9⟩
def clause : Clause := [[(-1,[15, 569]), (-1,[56, 159]), (1,[59, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (1,[14, 137]), (-1,[17, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(-1,[347, 157]), (-1,[357, 147]), (1,[137, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 6 8 0 2 3 7
def clause : Clause := [[(-1,[23, 678]), (-1,[237, 68]), (1,[37, 268]), (-1,[27, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨7,0,2,3,8⟩
def clause : Clause := [[(-1,[27, 378]), (1,[37, 278]), (-1,[78, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (1,[47, 137]), (-1,[17, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨7,2,3,5,8⟩
def clause : Clause := [[(-1,[237, 578]), (-1,[257, 378]), (1,[278, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 3 6 0 2 5 8
def clause : Clause := [[(-1,[25, 368]), (1,[258, 36]), (-1,[58, 236]), (-1,[28, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 5 6 0 2 3 8
def clause : Clause := [[(-1,[23, 568]), (-1,[238, 56]), (1,[38, 256]), (-1,[28, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 2 5 0 6 7 8
def clause : Clause := [[(1,[67, 258]), (-1,[678, 25]), (-1,[78, 256]), (-1,[68, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def terms : SignedPoly := earSupportTerms (0,2,3,4,5) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C83

namespace C84
def rel : Relation := Relation.six 7 9 3 5 1 6
def clause : Clause := [[(-1,[135, 679]), (1,[156, 379]), (-1,[136, 579]), (-1,[356, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (3,5,6,8)
def clause : Clause := [[(-1,[356]), (-1,[368]), (1,[358]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,1,9,7,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    ear_support_clause hs 0 2 3 4 5 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,2,3) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,3,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [71, 66, 54], ⟨25, true, (285771/1000000)⟩⟩, ⟨.polynomial 0, [25, 67, 55], ⟨27, false, (28771/62500)⟩⟩, ⟨.polynomial 1, [18, 68, 35], ⟨78, false, (340699/500000)⟩⟩, ⟨.polynomial 2, [55, 54, 30], ⟨289, true, (307847/1000000)⟩⟩, ⟨.polynomial 3, [77, 69, 3, 72, 24], ⟨28, true, (22493/200000)⟩⟩, ⟨.polynomial 4, [77, 70, 0, 72, 29], ⟨18, true, (2901/25000)⟩⟩, ⟨.polynomial 5, [79, 64, 78, 66, 31], ⟨123, true, (114183/1000000)⟩⟩, ⟨.polynomial 6, [80, 57, 76, 67, 28], ⟨235, true, (55883/250000)⟩⟩]
def state0 : List Endpoint := [⟨235, true, (55883/250000)⟩, ⟨123, true, (114183/1000000)⟩, ⟨18, true, (2901/25000)⟩, ⟨28, true, (22493/200000)⟩, ⟨289, true, (307847/1000000)⟩, ⟨78, false, (340699/500000)⟩, ⟨27, false, (28771/62500)⟩, ⟨25, true, (285771/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [78, 54, 77, 56, 16], ⟨36, true, (10861/62500)⟩⟩, ⟨.polynomial 8, [69, 55, 1, 57, 17], ⟨236, true, (19883/200000)⟩⟩, ⟨.polynomial 9, [59, 56, 58, 57, 18], ⟨136, true, (211769/1000000)⟩⟩, ⟨.polynomial 10, [69, 59, 68, 60, 26], ⟨146, true, (174287/1000000)⟩⟩, ⟨.polynomial 11, [81, 66, 78, 4, 36], ⟨357, true, (3387/31250)⟩⟩, ⟨.polynomial 12, [12, 58, 78, 5, 33], ⟨258, true, (142263/500000)⟩⟩, ⟨.polynomial 13, [80, 0, 79, 68, 38], ⟨578, true, (70399/500000)⟩⟩, ⟨.polynomial 14, [82, 46, 80, 49, 16], ⟨59, true, (28413/250000)⟩⟩]
def state1 : List Endpoint := [⟨59, true, (28413/250000)⟩, ⟨578, true, (70399/500000)⟩, ⟨258, true, (142263/500000)⟩, ⟨357, true, (3387/31250)⟩, ⟨146, true, (174287/1000000)⟩, ⟨136, true, (211769/1000000)⟩, ⟨236, true, (19883/200000)⟩, ⟨36, true, (10861/62500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [88, 54, 79, 74, 25], ⟨14, true, (144243/1000000)⟩⟩, ⟨.polynomial 16, [89, 51, 80, 72, 26], ⟨15, true, (1993/20000)⟩⟩, ⟨.polynomial 17, [76, 53, 73, 57, 21], ⟨127, true, (35839/200000)⟩⟩, ⟨.polynomial 18, [77, 49, 72, 58, 29], ⟨149, true, (103731/1000000)⟩⟩, ⟨.polynomial 19, [15, 65, 85, 79, 31], ⟨38, true, (23397/200000)⟩⟩, ⟨.polynomial 20, [86, 50, 83, 6, 18], ⟨568, true, (7121/62500)⟩⟩, ⟨.polynomial 21, [78, 53, 18, 62, 33], ⟨489, true, (64927/500000)⟩⟩, ⟨.polynomial 22, [52, 92, 84, 69, 85, 10, 29], ⟨67, true, (36273/200000)⟩⟩]
def state2 : List Endpoint := [⟨67, true, (36273/200000)⟩, ⟨489, true, (64927/500000)⟩, ⟨568, true, (7121/62500)⟩, ⟨38, true, (23397/200000)⟩, ⟨149, true, (103731/1000000)⟩, ⟨127, true, (35839/200000)⟩, ⟨15, true, (1993/20000)⟩, ⟨14, true, (144243/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [23, 63, 78, 7, 90, 82, 27], ⟨27, true, (39293/200000)⟩⟩, ⟨.polynomial 24, [24, 62, 90, 82, 20, 67, 36], ⟨46, true, (61943/500000)⟩⟩, ⟨.polynomial 25, [86, 62, 84, 72, 19, 68, 33], ⟨256, true, (32829/200000)⟩⟩, ⟨.polynomial 26, [10, 12, 66, 92, 91, 67, 28], ⟨47, true, (58717/500000)⟩⟩, ⟨.polynomial 27, [78, 55, 74, 5, 76, 59, 32], ⟨456, true, (97081/1000000)⟩⟩, ⟨.polynomial 28, [4, 95, 83], ⟨25, true, (76493/200000)⟩⟩, ⟨.polynomial 29, [21, 4, 78], ⟨34, true, (195331/500000)⟩⟩, ⟨.polynomial 30, [3, 97, 72], ⟨45, true, (151717/500000)⟩⟩]
def state3 : List Endpoint := [⟨45, true, (151717/500000)⟩, ⟨34, true, (195331/500000)⟩, ⟨25, true, (76493/200000)⟩, ⟨456, true, (97081/1000000)⟩, ⟨47, true, (58717/500000)⟩, ⟨256, true, (32829/200000)⟩, ⟨46, true, (61943/500000)⟩, ⟨27, true, (39293/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨45, true, (151717/500000)⟩, ⟨34, true, (195331/500000)⟩, ⟨25, true, (76493/200000)⟩, ⟨456, true, (97081/1000000)⟩, ⟨47, true, (58717/500000)⟩, ⟨256, true, (32829/200000)⟩, ⟨46, true, (61943/500000)⟩, ⟨27, true, (39293/200000)⟩, ⟨67, true, (36273/200000)⟩, ⟨568, true, (7121/62500)⟩, ⟨38, true, (23397/200000)⟩, ⟨149, true, (103731/1000000)⟩, ⟨127, true, (35839/200000)⟩, ⟨15, true, (1993/20000)⟩, ⟨59, true, (28413/250000)⟩, ⟨146, true, (174287/1000000)⟩, ⟨136, true, (211769/1000000)⟩, ⟨236, true, (19883/200000)⟩, ⟨18, true, (2901/25000)⟩, ⟨28, true, (22493/200000)⟩, ⟨27, false, (28771/62500)⟩, ⟨589, false, (82142440289/125000000000)⟩, ⟨459, false, (23251501847/62500000000)⟩, ⟨145, false, (229719/500000)⟩, ⟨359, false, (698881/1000000)⟩, ⟨358, false, (235136454677/500000000000)⟩, ⟨345, false, (235050171137/500000000000)⟩, ⟨129, false, (5106073757/12500000000)⟩, ⟨258, false, (409963123771/500000000000)⟩, ⟨125, false, (77274532413/100000000000)⟩, ⟨248, false, (30257709957/50000000000)⟩, ⟨124, false, (5388052157/6250000000)⟩, ⟨58, false, (433699/500000)⟩, ⟨48, false, (173211/250000)⟩, ⟨45, false, (8139260647/12500000000)⟩, ⟨38, false, (506191708037/1000000000000)⟩, ⟨35, false, (412723/500000)⟩, ⟨29, false, (5290267697/12500000000)⟩, ⟨28, false, (107805180211/200000000000)⟩, ⟨25, false, (25853438229/40000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (264949828863/500000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (270281/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (270281/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (264863545323/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 20, 21, 22, 26, 27, 30, 32, 34, 35, 37, 38, 40, 41, 43, 44, 45, 46, 48, 49, 50, 51, 52, 54, 55, 56, 58, 60, 61, 64, 66, 67, 69, 71, 72, 73, 75, 76, 78, 79, 80, 81, 84, 85, 86, 88, 89, 90, 91, 94, 95, 97, 98, 101, 104, 105] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [6, 63, 46], ⟨48, true, (154943/500000)⟩⟩, ⟨.polynomial 32, [9, 64, 43], ⟨78, true, (73473/200000)⟩⟩, ⟨.polynomial 33, [19, 62, 56], ⟨234, true, (57083/200000)⟩⟩, ⟨.polynomial 34, [61, 15, 48], ⟨125, true, (73039/200000)⟩⟩, ⟨.polynomial 35, [9, 60, 13], ⟨258, true, (371081/1000000)⟩⟩, ⟨.polynomial 36, [59, 57, 8], ⟨345, true, (283081/1000000)⟩⟩, ⟨.polynomial 37, [3], ⟨123, true, (57083/200000)⟩⟩, ⟨.polynomial 38, [20], ⟨13, true, (1993/20000)⟩⟩]
def state4 : List Endpoint := [⟨13, true, (1993/20000)⟩, ⟨123, true, (57083/200000)⟩, ⟨345, true, (283081/1000000)⟩, ⟨258, true, (371081/1000000)⟩, ⟨125, true, (73039/200000)⟩, ⟨234, true, (57083/200000)⟩, ⟨78, true, (73473/200000)⟩, ⟨48, true, (154943/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [58], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 40, [3], ⟨135, false, (716919/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [49, 68, 76, 17, 79, 46], ⟨37, false, (574521/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [50, 69, 77, 18, 30, 43], ⟨78, false, (376/625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,8, true⟩, [51, 70, 78, 19, 50, 40], ⟨278, false, (661531/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [52, 71, 79, 20, 5, 6, 3], ⟨137, false, (455201/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [53, 72, 80, 21, 13, 73, 62], ⟨478, true, (15097/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [54, 73, 81, 22, 80, 10], ⟨578, true, (38313/250000)⟩⟩]
def state5 : List Endpoint := [⟨578, true, (38313/250000)⟩, ⟨478, true, (15097/100000)⟩, ⟨137, false, (455201/1000000)⟩, ⟨278, false, (661531/1000000)⟩, ⟨78, false, (376/625)⟩, ⟨37, false, (574521/1000000)⟩, ⟨135, false, (716919/1000000)⟩, ⟨134, false, (721/1000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [50, 65, 82, 20, 80, 27, 60], ⟨179, true, (23633/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [50, 63, 80, 23, 86, 14, 79], ⟨236, true, (118827/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [50, 2, 16, 84, 53, 43], ⟨378, false, (436707/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,2, true⟩, [7, 61, 82, 27, 39, 57], ⟨26, false, (88707/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, false⟩, [8, 62, 83, 28, 22, 78, 48], ⟨256, false, (19717/40000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,7, false⟩, [9, 63, 84, 29, 28, 8], ⟨267, false, (426631/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [10, 64, 85, 30, 22, 71, 70], ⟨456, true, (12553/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [11, 65, 86, 31, 88, 7], ⟨568, true, (65487/500000)⟩⟩]
def state6 : List Endpoint := [⟨568, true, (65487/500000)⟩, ⟨456, true, (12553/100000)⟩, ⟨267, false, (426631/1000000)⟩, ⟨256, false, (19717/40000)⟩, ⟨26, false, (88707/200000)⟩, ⟨378, false, (436707/1000000)⟩, ⟨236, true, (118827/1000000)⟩, ⟨179, true, (23633/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [54, 70, 80, 84, 82, 73, 8], ⟨567, true, (102259/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [54, 70, 37, 83, 7, 77, 41], ⟨367, true, (55201/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [52, 3, 78, 80, 27, 93], ⟨36, true, (569/3125)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,5, false⟩, [53, 4, 79, 81, 63, 61], ⟨56, false, (313833/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [54, 5, 80, 82, 21, 89, 24], ⟨126, true, (351673/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 4,1, true⟩, [55, 6, 81, 83, 20, 79], ⟨146, false, (76107/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [56, 7, 82, 84, 20, 53], ⟨156, false, (262077/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,9, true⟩, [57, 8, 83, 85, 55, 53], ⟨569, false, (12399/25000)⟩⟩]
def state7 : List Endpoint := [⟨569, false, (12399/25000)⟩, ⟨156, false, (262077/500000)⟩, ⟨146, false, (76107/200000)⟩, ⟨126, true, (351673/1000000)⟩, ⟨56, false, (313833/500000)⟩, ⟨36, true, (569/3125)⟩, ⟨367, true, (55201/500000)⟩, ⟨567, true, (102259/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [23, 47, 48, 86, 29, 25], ⟨236, true, (24129/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [14, 75, 84, 7, 27, 82, 81], ⟨456, true, (133479/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [2, 75, 77, 9, 30, 5, 91], ⟨127, true, (38509/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [56, 75, 78, 19, 48, 53, 99], ⟨17, true, (97201/1000000)⟩⟩, ⟨.polynomial 41, [9, 42, 90], ⟨34, true, (199483/500000)⟩⟩, ⟨.polynomial 42, [4, 97, 91], ⟨234, true, (61329/200000)⟩⟩, ⟨.polynomial 43, [96, 3, 83], ⟨125, true, (75709/200000)⟩⟩, ⟨.polynomial 44, [93, 91, 5], ⟨345, true, (319479/1000000)⟩⟩]
def state8 : List Endpoint := [⟨345, true, (319479/1000000)⟩, ⟨125, true, (75709/200000)⟩, ⟨234, true, (61329/200000)⟩, ⟨34, true, (199483/500000)⟩, ⟨17, true, (97201/1000000)⟩, ⟨127, true, (38509/200000)⟩, ⟨456, true, (133479/1000000)⟩, ⟨236, true, (24129/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨345, true, (319479/1000000)⟩, ⟨125, true, (75709/200000)⟩, ⟨234, true, (61329/200000)⟩, ⟨34, true, (199483/500000)⟩, ⟨17, true, (97201/1000000)⟩, ⟨456, true, (133479/1000000)⟩, ⟨569, false, (12399/25000)⟩, ⟨156, false, (262077/500000)⟩, ⟨146, false, (76107/200000)⟩, ⟨126, true, (351673/1000000)⟩, ⟨56, false, (313833/500000)⟩, ⟨567, true, (102259/1000000)⟩, ⟨568, true, (65487/500000)⟩, ⟨267, false, (426631/1000000)⟩, ⟨256, false, (19717/40000)⟩, ⟨26, false, (88707/200000)⟩, ⟨378, false, (436707/1000000)⟩, ⟨179, true, (23633/250000)⟩, ⟨478, true, (15097/100000)⟩, ⟨137, false, (455201/1000000)⟩, ⟨278, false, (661531/1000000)⟩, ⟨78, false, (376/625)⟩, ⟨37, false, (574521/1000000)⟩, ⟨135, false, (716919/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (57083/200000)⟩, ⟨78, true, (73473/200000)⟩, ⟨45, true, (151717/500000)⟩, ⟨25, true, (76493/200000)⟩, ⟨38, true, (23397/200000)⟩, ⟨149, true, (103731/1000000)⟩, ⟨59, true, (28413/250000)⟩, ⟨136, true, (211769/1000000)⟩, ⟨27, false, (28771/62500)⟩, ⟨145, false, (229719/500000)⟩, ⟨358, false, (235136454677/500000000000)⟩, ⟨345, false, (235050171137/500000000000)⟩, ⟨129, false, (5106073757/12500000000)⟩, ⟨258, false, (409963123771/500000000000)⟩, ⟨125, false, (77274532413/100000000000)⟩, ⟨248, false, (30257709957/50000000000)⟩, ⟨124, false, (5388052157/6250000000)⟩, ⟨58, false, (433699/500000)⟩, ⟨45, false, (8139260647/12500000000)⟩, ⟨38, false, (506191708037/1000000000000)⟩, ⟨35, false, (412723/500000)⟩, ⟨29, false, (5290267697/12500000000)⟩, ⟨28, false, (107805180211/200000000000)⟩, ⟨25, false, (25853438229/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (264949828863/500000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (270281/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (270281/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (264863545323/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 15, 16, 18, 19, 20, 21, 23, 25, 26, 27, 28, 29, 30, 31, 33, 38, 40, 42, 50, 51, 54, 56, 60, 63, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [59, 58, 12], ⟨358, true, (158487/500000)⟩⟩, ⟨.polynomial 3, [75, 71, 29, 30, 46], ⟨28, true, (66197/500000)⟩⟩, ⟨.polynomial 46, [30, 71, 75, 33, 48], ⟨15, true, (54509/500000)⟩⟩, ⟨.polynomial 7, [6, 62, 75, 64, 39], ⟨36, true, (183723/1000000)⟩⟩, ⟨.polynomial 47, [6, 64, 29, 4, 28], ⟨235, true, (351837/1000000)⟩⟩, ⟨.polynomial 48, [7, 62, 71, 5, 29], ⟨245, true, (179093/500000)⟩⟩, ⟨.polynomial 11, [78, 70, 77, 1, 54], ⟨357, true, (63423/500000)⟩⟩, ⟨.polynomial 12, [35, 6, 77, 2, 52], ⟨258, true, (442677/1000000)⟩⟩]
def state9 : List Endpoint := [⟨258, true, (442677/1000000)⟩, ⟨357, true, (63423/500000)⟩, ⟨245, true, (179093/500000)⟩, ⟨235, true, (351837/1000000)⟩, ⟨36, true, (183723/1000000)⟩, ⟨15, true, (54509/500000)⟩, ⟨28, true, (66197/500000)⟩, ⟨358, true, (158487/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 49, [35, 72, 79, 2, 56], ⟨457, true, (95199/1000000)⟩⟩, ⟨.polynomial 13, [80, 1, 79, 73, 57], ⟨578, true, (81777/500000)⟩⟩, ⟨.polynomial 15, [83, 40, 79, 76, 47], ⟨14, true, (73343/500000)⟩⟩, ⟨.polynomial 50, [36, 63, 74, 71, 50], ⟨139, true, (98123/1000000)⟩⟩, ⟨.polynomial 51, [74, 29, 0, 67, 31], ⟨149, true, (66153/500000)⟩⟩, ⟨.polynomial 52, [78, 45, 22, 74, 21], ⟨236, true, (137701/1000000)⟩⟩, ⟨.polynomial 19, [12, 13, 84, 81, 52], ⟨38, true, (64949/500000)⟩⟩, ⟨.polynomial 20, [85, 65, 83, 5, 36], ⟨568, true, (132567/1000000)⟩⟩]
def state10 : List Endpoint := [⟨568, true, (132567/1000000)⟩, ⟨38, true, (64949/500000)⟩, ⟨236, true, (137701/1000000)⟩, ⟨149, true, (66153/500000)⟩, ⟨139, true, (98123/1000000)⟩, ⟨14, true, (73343/500000)⟩, ⟨578, true, (81777/500000)⟩, ⟨457, true, (95199/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 53, [16, 25, 73, 2, 76, 81, 40], ⟨256, true, (277463/1000000)⟩⟩, ⟨.polynomial 54, [6, 10, 72, 89, 21, 17, 40], ⟨47, true, (68993/500000)⟩⟩, ⟨.polynomial 22, [68, 90, 44, 77, 86, 11, 53], ⟨67, true, (202491/1000000)⟩⟩, ⟨.polynomial 23, [47, 74, 83, 8, 90, 85, 53], ⟨27, true, (54133/250000)⟩⟩, ⟨.polynomial 24, [48, 74, 90, 85, 18, 25, 58], ⟨46, true, (2873/20000)⟩⟩, ⟨.polynomial 55, [95, 5, 16, 89, 49, 79, 66], ⟨268, true, (48833/500000)⟩⟩, ⟨.polynomial 56, [22, 72, 81, 40, 83, 12, 38], ⟨456, true, (27003/200000)⟩⟩, ⟨.polynomial 57, [24, 72, 32, 74, 6, 40, 30], ⟨279, true, (89801/500000)⟩⟩]
def state11 : List Endpoint := [⟨279, true, (89801/500000)⟩, ⟨456, true, (27003/200000)⟩, ⟨268, true, (48833/500000)⟩, ⟨46, true, (2873/20000)⟩, ⟨27, true, (54133/250000)⟩, ⟨67, true, (202491/1000000)⟩, ⟨47, true, (68993/500000)⟩, ⟨256, true, (277463/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 28, [4, 95, 88], ⟨25, true, (100633/250000)⟩⟩, ⟨.polynomial 29, [21, 4, 86], ⟨34, true, (420373/1000000)⟩⟩, ⟨.polynomial 30, [8, 97, 17], ⟨45, true, (65237/200000)⟩⟩, ⟨.polynomial 32, [8, 95, 77], ⟨78, true, (388491/1000000)⟩⟩, ⟨.polynomial 33, [14, 93, 89], ⟨234, true, (323701/1000000)⟩⟩, ⟨.polynomial 35, [12, 7, 13], ⟨258, true, (31731/62500)⟩⟩, ⟨.polynomial 58, [94, 6, 81], ⟨259, true, (182801/500000)⟩⟩, ⟨.polynomial 36, [92, 90, 8], ⟨345, true, (64203/200000)⟩⟩]
def state12 : List Endpoint := [⟨345, true, (64203/200000)⟩, ⟨259, true, (182801/500000)⟩, ⟨258, true, (31731/62500)⟩, ⟨234, true, (323701/1000000)⟩, ⟨78, true, (388491/1000000)⟩, ⟨45, true, (65237/200000)⟩, ⟨34, true, (420373/1000000)⟩, ⟨25, true, (100633/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨345, true, (64203/200000)⟩, ⟨259, true, (182801/500000)⟩, ⟨258, true, (31731/62500)⟩, ⟨234, true, (323701/1000000)⟩, ⟨78, true, (388491/1000000)⟩, ⟨45, true, (65237/200000)⟩, ⟨34, true, (420373/1000000)⟩, ⟨25, true, (100633/250000)⟩, ⟨456, true, (27003/200000)⟩, ⟨268, true, (48833/500000)⟩, ⟨46, true, (2873/20000)⟩, ⟨27, true, (54133/250000)⟩, ⟨67, true, (202491/1000000)⟩, ⟨47, true, (68993/500000)⟩, ⟨256, true, (277463/1000000)⟩, ⟨38, true, (64949/500000)⟩, ⟨236, true, (137701/1000000)⟩, ⟨149, true, (66153/500000)⟩, ⟨14, true, (73343/500000)⟩, ⟨457, true, (95199/1000000)⟩, ⟨245, true, (179093/500000)⟩, ⟨235, true, (351837/1000000)⟩, ⟨15, true, (54509/500000)⟩, ⟨28, true, (66197/500000)⟩, ⟨125, true, (75709/200000)⟩, ⟨569, false, (12399/25000)⟩, ⟨126, true, (351673/1000000)⟩, ⟨56, false, (313833/500000)⟩, ⟨567, true, (102259/1000000)⟩, ⟨267, false, (426631/1000000)⟩, ⟨256, false, (19717/40000)⟩, ⟨26, false, (88707/200000)⟩, ⟨278, false, (661531/1000000)⟩, ⟨37, false, (574521/1000000)⟩, ⟨136, true, (211769/1000000)⟩, ⟨27, false, (28771/62500)⟩, ⟨145, false, (229719/500000)⟩, ⟨358, false, (235136454677/500000000000)⟩, ⟨345, false, (235050171137/500000000000)⟩, ⟨258, false, (409963123771/500000000000)⟩, ⟨125, false, (77274532413/100000000000)⟩, ⟨248, false, (30257709957/50000000000)⟩, ⟨124, false, (5388052157/6250000000)⟩, ⟨58, false, (433699/500000)⟩, ⟨45, false, (8139260647/12500000000)⟩, ⟨38, false, (506191708037/1000000000000)⟩, ⟨35, false, (412723/500000)⟩, ⟨29, false, (5290267697/12500000000)⟩, ⟨28, false, (107805180211/200000000000)⟩, ⟨25, false, (25853438229/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (264949828863/500000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (270281/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (270281/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (264863545323/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 23, 26, 27, 29, 30, 33, 38, 41, 42, 43, 45, 46, 47, 52, 54, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 59, [19, 56, 54], ⟨145, true, (281199/1000000)⟩⟩, ⟨.polynomial 60, [2, 50], ⟨59, true, (134613/1000000)⟩⟩, ⟨.polynomial 61, [28, 31], ⟨127, true, (205011/1000000)⟩⟩, ⟨.polynomial 37, [6], ⟨123, true, (323701/1000000)⟩⟩, ⟨.polynomial 38, [26], ⟨13, true, (54509/500000)⟩⟩, ⟨.polynomial 39, [4], ⟨134, false, (718801/1000000)⟩⟩, ⟨.polynomial 40, [6], ⟨135, false, (135797/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [56, 71, 78, 18, 30, 50], ⟨78, false, (149683/250000)⟩⟩]
def state13 : List Endpoint := [⟨78, false, (149683/250000)⟩, ⟨135, false, (135797/200000)⟩, ⟨134, false, (718801/1000000)⟩, ⟨13, true, (54509/500000)⟩, ⟨123, true, (323701/1000000)⟩, ⟨127, true, (205011/1000000)⟩, ⟨59, true, (134613/1000000)⟩, ⟨145, true, (281199/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [57, 72, 79, 19, 3, 4, 1], ⟨137, false, (421327/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [58, 73, 80, 20, 14, 29], ⟨457, true, (12309/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [59, 74, 81, 21, 80, 12], ⟨578, true, (172909/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [55, 1, 82, 24, 80, 28, 64], ⟨179, true, (98613/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,6, true⟩, [39, 40, 24, 83, 43, 42], ⟨267, false, (411843/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [56, 2, 17, 84, 58, 50], ⟨378, false, (54479/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,2, true⟩, [6, 65, 82, 26, 49, 62], ⟨26, false, (221539/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, false⟩, [7, 66, 83, 27, 22, 79, 54], ⟨256, false, (488241/1000000)⟩⟩]
def state14 : List Endpoint := [⟨256, false, (488241/1000000)⟩, ⟨26, false, (221539/500000)⟩, ⟨378, false, (54479/125000)⟩, ⟨267, false, (411843/1000000)⟩, ⟨179, true, (98613/1000000)⟩, ⟨578, true, (172909/1000000)⟩, ⟨457, true, (12309/125000)⟩, ⟨137, false, (421327/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [8, 67, 84, 28, 86, 5], ⟨568, true, (26931/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [58, 72, 26, 82, 81, 7, 6], ⟨567, true, (106163/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [58, 72, 15, 82, 21, 18, 80], ⟨347, true, (4347/12500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [59, 73, 16, 83, 35, 78, 53], ⟨367, true, (112673/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [58, 28, 79, 81, 26, 92], ⟨36, true, (93979/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [59, 29, 80, 82, 16, 39, 43], ⟨16, true, (116469/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [60, 30, 81, 83, 18, 88, 46], ⟨126, true, (94363/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 4,1, true⟩, [61, 31, 82, 84, 17, 22], ⟨146, false, (378771/1000000)⟩⟩]
def state15 : List Endpoint := [⟨146, false, (378771/1000000)⟩, ⟨126, true, (94363/250000)⟩, ⟨16, true, (116469/1000000)⟩, ⟨36, true, (93979/500000)⟩, ⟨367, true, (112673/1000000)⟩, ⟨347, true, (4347/12500)⟩, ⟨567, true, (106163/1000000)⟩, ⟨568, true, (26931/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [62, 32, 83, 85, 17, 60], ⟨156, false, (501229/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [11, 76, 83, 5, 25, 15, 82], ⟨456, true, (71411/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [62, 80, 82, 16, 29, 47, 22], ⟨237, true, (82349/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [52, 77, 79, 9, 49, 5, 96], ⟨17, true, (25101/250000)⟩⟩, ⟨.polynomial 41, [7, 38, 89], ⟨34, true, (13269/31250)⟩⟩, ⟨.polynomial 62, [100, 41, 11], ⟨56, true, (200827/500000)⟩⟩, ⟨.polynomial 43, [94, 27, 84], ⟨125, true, (391011/1000000)⟩⟩, ⟨.polynomial 63, [45, 40, 14], ⟨258, true, (63723/125000)⟩⟩]
def state16 : List Endpoint := [⟨258, true, (63723/125000)⟩, ⟨125, true, (391011/1000000)⟩, ⟨56, true, (200827/500000)⟩, ⟨34, true, (13269/31250)⟩, ⟨17, true, (25101/250000)⟩, ⟨237, true, (82349/250000)⟩, ⟨456, true, (71411/500000)⟩, ⟨156, false, (501229/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨258, true, (63723/125000)⟩, ⟨125, true, (391011/1000000)⟩, ⟨56, true, (200827/500000)⟩, ⟨34, true, (13269/31250)⟩, ⟨17, true, (25101/250000)⟩, ⟨237, true, (82349/250000)⟩, ⟨456, true, (71411/500000)⟩, ⟨156, false, (501229/1000000)⟩, ⟨146, false, (378771/1000000)⟩, ⟨126, true, (94363/250000)⟩, ⟨347, true, (4347/12500)⟩, ⟨567, true, (106163/1000000)⟩, ⟨568, true, (26931/200000)⟩, ⟨256, false, (488241/1000000)⟩, ⟨26, false, (221539/500000)⟩, ⟨267, false, (411843/1000000)⟩, ⟨179, true, (98613/1000000)⟩, ⟨457, true, (12309/125000)⟩, ⟨137, false, (421327/1000000)⟩, ⟨78, false, (149683/250000)⟩, ⟨135, false, (135797/200000)⟩, ⟨134, false, (718801/1000000)⟩, ⟨123, true, (323701/1000000)⟩, ⟨59, true, (134613/1000000)⟩, ⟨234, true, (323701/1000000)⟩, ⟨78, true, (388491/1000000)⟩, ⟨25, true, (100633/250000)⟩, ⟨38, true, (64949/500000)⟩, ⟨149, true, (66153/500000)⟩, ⟨14, true, (73343/500000)⟩, ⟨569, false, (12399/25000)⟩, ⟨56, false, (313833/500000)⟩, ⟨278, false, (661531/1000000)⟩, ⟨37, false, (574521/1000000)⟩, ⟨136, true, (211769/1000000)⟩, ⟨27, false, (28771/62500)⟩, ⟨145, false, (229719/500000)⟩, ⟨358, false, (235136454677/500000000000)⟩, ⟨345, false, (235050171137/500000000000)⟩, ⟨258, false, (409963123771/500000000000)⟩, ⟨125, false, (77274532413/100000000000)⟩, ⟨248, false, (30257709957/50000000000)⟩, ⟨124, false, (5388052157/6250000000)⟩, ⟨58, false, (433699/500000)⟩, ⟨45, false, (8139260647/12500000000)⟩, ⟨38, false, (506191708037/1000000000000)⟩, ⟨35, false, (412723/500000)⟩, ⟨29, false, (5290267697/12500000000)⟩, ⟨28, false, (107805180211/200000000000)⟩, ⟨25, false, (25853438229/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (264949828863/500000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (270281/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (270281/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (264863545323/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 25, 26, 28, 30, 35, 36, 39, 47, 49, 50, 57, 59, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 44, [61, 59, 6], ⟨345, true, (164411/500000)⟩⟩, ⟨.polynomial 45, [60, 59, 13], ⟨358, true, (64131/200000)⟩⟩, ⟨.polynomial 64, [19, 58, 56], ⟨145, true, (35559/125000)⟩⟩, ⟨.polynomial 65, [14, 55, 53], ⟨569, true, (292163/1000000)⟩⟩, ⟨.polynomial 3, [78, 74, 30, 31, 50], ⟨28, true, (28307/200000)⟩⟩, ⟨.polynomial 46, [31, 74, 78, 28, 52], ⟨15, true, (118033/1000000)⟩⟩, ⟨.polynomial 7, [9, 65, 78, 67, 44], ⟨36, true, (47199/250000)⟩⟩, ⟨.polynomial 47, [31, 67, 29, 6, 28], ⟨235, true, (48339/125000)⟩⟩]
def state17 : List Endpoint := [⟨235, true, (48339/125000)⟩, ⟨36, true, (47199/250000)⟩, ⟨15, true, (118033/1000000)⟩, ⟨28, true, (28307/200000)⟩, ⟨569, true, (292163/1000000)⟩, ⟨145, true, (35559/125000)⟩, ⟨358, true, (64131/200000)⟩, ⟨345, true, (164411/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 11, [80, 72, 79, 0, 57], ⟨357, true, (16483/125000)⟩⟩, ⟨.polynomial 13, [80, 9, 79, 73, 58], ⟨578, true, (17321/100000)⟩⟩, ⟨.polynomial 66, [4, 6, 12, 63, 17], ⟨59, true, (5733/40000)⟩⟩, ⟨.polynomial 67, [84, 73, 40, 33, 53], ⟨13, true, (7087/62500)⟩⟩, ⟨.polynomial 68, [0, 68, 16, 74, 30], ⟨14, true, (153847/1000000)⟩⟩, ⟨.polynomial 69, [35, 41, 76, 75, 55], ⟨139, true, (107993/1000000)⟩⟩, ⟨.polynomial 51, [76, 30, 0, 70, 32], ⟨149, true, (150357/1000000)⟩⟩, ⟨.polynomial 52, [80, 49, 24, 76, 23], ⟨236, true, (144671/1000000)⟩⟩]
def state18 : List Endpoint := [⟨236, true, (144671/1000000)⟩, ⟨149, true, (150357/1000000)⟩, ⟨139, true, (107993/1000000)⟩, ⟨14, true, (153847/1000000)⟩, ⟨13, true, (7087/62500)⟩, ⟨59, true, (5733/40000)⟩, ⟨578, true, (17321/100000)⟩, ⟨357, true, (16483/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 70, [26, 70, 7, 72, 34], ⟨457, true, (105867/1000000)⟩⟩, ⟨.polynomial 19, [12, 15, 87, 84, 56], ⟨38, true, (33517/250000)⟩⟩, ⟨.polynomial 20, [88, 69, 86, 8, 37], ⟨568, true, (67351/500000)⟩⟩, ⟨.polynomial 71, [37, 63, 81, 90, 75, 91, 29], ⟨15, false, (62833/125000)⟩⟩, ⟨.polynomial 53, [19, 29, 17, 4, 80, 85, 41], ⟨256, true, (298483/1000000)⟩⟩, ⟨.polynomial 54, [8, 12, 77, 93, 25, 20, 41], ⟨47, true, (75529/500000)⟩⟩, ⟨.polynomial 22, [73, 94, 47, 81, 90, 13, 59], ⟨67, true, (207661/1000000)⟩⟩, ⟨.polynomial 23, [49, 79, 87, 10, 94, 89, 59], ⟨27, true, (55511/250000)⟩⟩]
def state19 : List Endpoint := [⟨27, true, (55511/250000)⟩, ⟨67, true, (207661/1000000)⟩, ⟨47, true, (75529/500000)⟩, ⟨256, true, (298483/1000000)⟩, ⟨15, false, (62833/125000)⟩, ⟨568, true, (67351/500000)⟩, ⟨38, true, (33517/250000)⟩, ⟨457, true, (105867/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 24, [50, 79, 94, 89, 19, 30, 63], ⟨46, true, (149027/1000000)⟩⟩, ⟨.polynomial 72, [99, 76, 30, 93, 1, 83, 58], ⟨268, true, (52159/500000)⟩⟩, ⟨.polynomial 28, [2, 97, 90], ⟨25, true, (102011/250000)⟩⟩, ⟨.polynomial 29, [20, 2, 88], ⟨34, true, (430823/1000000)⟩⟩, ⟨.polynomial 30, [6, 99, 11], ⟨45, true, (13997/40000)⟩⟩, ⟨.polynomial 32, [6, 97, 80], ⟨78, true, (393661/1000000)⟩⟩, ⟨.polynomial 33, [14, 95, 91], ⟨234, true, (330671/1000000)⟩⟩, ⟨.polynomial 35, [10, 5, 12], ⟨258, true, (537503/1000000)⟩⟩]
def state20 : List Endpoint := [⟨258, true, (537503/1000000)⟩, ⟨234, true, (330671/1000000)⟩, ⟨78, true, (393661/1000000)⟩, ⟨45, true, (13997/40000)⟩, ⟨34, true, (430823/1000000)⟩, ⟨25, true, (102011/250000)⟩, ⟨268, true, (52159/500000)⟩, ⟨46, true, (149027/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨258, true, (537503/1000000)⟩, ⟨234, true, (330671/1000000)⟩, ⟨78, true, (393661/1000000)⟩, ⟨45, true, (13997/40000)⟩, ⟨34, true, (430823/1000000)⟩, ⟨25, true, (102011/250000)⟩, ⟨268, true, (52159/500000)⟩, ⟨46, true, (149027/1000000)⟩, ⟨27, true, (55511/250000)⟩, ⟨67, true, (207661/1000000)⟩, ⟨47, true, (75529/500000)⟩, ⟨256, true, (298483/1000000)⟩, ⟨15, false, (62833/125000)⟩, ⟨38, true, (33517/250000)⟩, ⟨457, true, (105867/1000000)⟩, ⟨236, true, (144671/1000000)⟩, ⟨149, true, (150357/1000000)⟩, ⟨14, true, (153847/1000000)⟩, ⟨59, true, (5733/40000)⟩, ⟨235, true, (48339/125000)⟩, ⟨36, true, (47199/250000)⟩, ⟨15, true, (118033/1000000)⟩, ⟨345, true, (164411/500000)⟩, ⟨125, true, (391011/1000000)⟩, ⟨456, true, (71411/500000)⟩, ⟨126, true, (94363/250000)⟩, ⟨567, true, (106163/1000000)⟩, ⟨256, false, (488241/1000000)⟩, ⟨26, false, (221539/500000)⟩, ⟨267, false, (411843/1000000)⟩, ⟨569, false, (12399/25000)⟩, ⟨56, false, (313833/500000)⟩, ⟨278, false, (661531/1000000)⟩, ⟨37, false, (574521/1000000)⟩, ⟨136, true, (211769/1000000)⟩, ⟨27, false, (28771/62500)⟩, ⟨145, false, (229719/500000)⟩, ⟨358, false, (235136454677/500000000000)⟩, ⟨345, false, (235050171137/500000000000)⟩, ⟨258, false, (409963123771/500000000000)⟩, ⟨125, false, (77274532413/100000000000)⟩, ⟨248, false, (30257709957/50000000000)⟩, ⟨124, false, (5388052157/6250000000)⟩, ⟨58, false, (433699/500000)⟩, ⟨45, false, (8139260647/12500000000)⟩, ⟨38, false, (506191708037/1000000000000)⟩, ⟨35, false, (412723/500000)⟩, ⟨29, false, (5290267697/12500000000)⟩, ⟨28, false, (107805180211/200000000000)⟩, ⟨25, false, (25853438229/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (264949828863/500000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (270281/500000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (270281/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (264863545323/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 21, 24, 25, 26, 31, 33, 38, 41, 43, 45, 46, 47, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 59, [14, 56, 54], ⟨145, true, (291867/1000000)⟩⟩, ⟨.polynomial 61, [26, 30], ⟨127, true, (28187/125000)⟩⟩, ⟨.polynomial 37, [3], ⟨123, true, (330671/1000000)⟩⟩, ⟨.polynomial 38, [24], ⟨13, true, (118033/1000000)⟩⟩, ⟨.polynomial 39, [3], ⟨134, false, (708133/1000000)⟩⟩, ⟨.polynomial 40, [27], ⟨135, false, (335589/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [55, 69, 76, 14, 2, 3, 0], ⟨137, false, (206733/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [56, 70, 77, 15, 27, 22, 66], ⟨367, true, (57109/500000)⟩⟩]
def state21 : List Endpoint := [⟨367, true, (57109/500000)⟩, ⟨137, false, (206733/500000)⟩, ⟨135, false, (335589/500000)⟩, ⟨134, false, (708133/1000000)⟩, ⟨13, true, (118033/1000000)⟩, ⟨123, true, (330671/1000000)⟩, ⟨127, true, (28187/125000)⟩, ⟨145, true, (291867/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [57, 71, 78, 16, 77, 8], ⟨578, true, (88599/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [53, 23, 79, 19, 77, 25, 62], ⟨179, true, (12649/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,6, true⟩, [41, 36, 19, 80, 38, 37], ⟨267, false, (408261/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [54, 2, 13, 81, 54], ⟨78, false, (1493/2500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [55, 3, 14, 82, 57, 49], ⟨378, false, (217809/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,2, true⟩, [1, 64, 80, 22, 48, 61], ⟨26, false, (27677/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, false⟩, [2, 65, 81, 23, 19, 77, 53], ⟨256, false, (121633/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [3, 66, 82, 24, 84, 6], ⟨568, true, (33917/250000)⟩⟩]
def state22 : List Endpoint := [⟨568, true, (33917/250000)⟩, ⟨256, false, (121633/250000)⟩, ⟨26, false, (27677/62500)⟩, ⟨378, false, (217809/500000)⟩, ⟨78, false, (1493/2500)⟩, ⟨267, false, (408261/1000000)⟩, ⟨179, true, (12649/125000)⟩, ⟨578, true, (88599/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [57, 71, 22, 80, 21, 19, 85], ⟨56, true, (205867/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [58, 72, 23, 81, 80, 31, 8], ⟨567, true, (108157/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [58, 72, 16, 81, 19, 40, 80], ⟨347, true, (354527/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [57, 43, 78, 80, 23, 90], ⟨36, true, (7601/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [58, 44, 79, 81, 16, 37, 41], ⟨16, true, (62559/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [59, 45, 80, 82, 18, 86, 44], ⟨126, true, (38413/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 4,1, true⟩, [60, 46, 81, 83, 17, 21], ⟨146, false, (370213/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [61, 47, 82, 84, 17, 59], ⟨156, false, (496511/1000000)⟩⟩]
def state23 : List Endpoint := [⟨156, false, (496511/1000000)⟩, ⟨146, false, (370213/1000000)⟩, ⟨126, true, (38413/100000)⟩, ⟨16, true, (62559/500000)⟩, ⟨36, true, (7601/40000)⟩, ⟨347, true, (354527/1000000)⟩, ⟨567, true, (108157/1000000)⟩, ⟨56, true, (205867/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [11, 75, 82, 16, 46, 38, 81], ⟨456, true, (36523/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [61, 79, 81, 39, 26, 44, 22], ⟨237, true, (171007/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [56, 76, 78, 8, 47, 5, 94], ⟨17, true, (25929/250000)⟩⟩, ⟨.polynomial 41, [7, 34, 88], ⟨34, true, (108013/250000)⟩⟩, ⟨.polynomial 43, [91, 26, 82], ⟨125, true, (51437/125000)⟩⟩, ⟨.polynomial 63, [40, 35, 13], ⟨258, true, (538469/1000000)⟩⟩, ⟨.polynomial 44, [91, 89, 5], ⟨345, true, (83023/250000)⟩⟩, ⟨.polynomial 45, [90, 89, 15], ⟨358, true, (80417/250000)⟩⟩]
def state24 : List Endpoint := [⟨358, true, (80417/250000)⟩, ⟨345, true, (83023/250000)⟩, ⟨258, true, (538469/1000000)⟩, ⟨125, true, (51437/125000)⟩, ⟨34, true, (108013/250000)⟩, ⟨17, true, (25929/250000)⟩, ⟨237, true, (171007/500000)⟩, ⟨456, true, (36523/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 73, [24, 90, 83], ⟨378, true, (150109/500000)⟩⟩, ⟨.polynomial 65, [15, 85, 83], ⟨569, true, (294157/1000000)⟩⟩, ⟨.polynomial 3, [107, 103, 39, 47, 80], ⟨28, true, (9029/62500)⟩⟩, ⟨.polynomial 46, [40, 103, 107, 53, 82], ⟨15, true, (121159/1000000)⟩⟩, ⟨.polynomial 7, [8, 95, 107, 97, 74], ⟨36, true, (47567/250000)⟩⟩, ⟨.polynomial 47, [38, 97, 34, 6, 32], ⟨235, true, (402517/1000000)⟩⟩, ⟨.polynomial 11, [109, 101, 108, 0, 87], ⟨357, true, (67069/500000)⟩⟩, ⟨.polynomial 13, [109, 9, 108, 102, 88], ⟨578, true, (177337/1000000)⟩⟩]
def state25 : List Endpoint := [⟨578, true, (177337/1000000)⟩, ⟨357, true, (67069/500000)⟩, ⟨235, true, (402517/1000000)⟩, ⟨36, true, (47567/250000)⟩, ⟨15, true, (121159/1000000)⟩, ⟨28, true, (9029/62500)⟩, ⟨569, true, (294157/1000000)⟩, ⟨378, true, (150109/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨578, true, (177337/1000000)⟩, ⟨357, true, (67069/500000)⟩, ⟨235, true, (402517/1000000)⟩, ⟨36, true, (47567/250000)⟩, ⟨15, true, (121159/1000000)⟩, ⟨28, true, (9029/62500)⟩, ⟨569, true, (294157/1000000)⟩, ⟨378, true, (150109/500000)⟩, ⟨358, true, (80417/250000)⟩, ⟨345, true, (83023/250000)⟩, ⟨125, true, (51437/125000)⟩, ⟨17, true, (25929/250000)⟩, ⟨237, true, (171007/500000)⟩, ⟨456, true, (36523/250000)⟩, ⟨156, false, (496511/1000000)⟩, ⟨146, false, (370213/1000000)⟩, ⟨126, true, (38413/100000)⟩, ⟨347, true, (354527/1000000)⟩, ⟨567, true, (108157/1000000)⟩, ⟨56, true, (205867/500000)⟩, ⟨256, false, (121633/250000)⟩, ⟨26, false, (27677/62500)⟩, ⟨78, false, (1493/2500)⟩, ⟨267, false, (408261/1000000)⟩, ⟨179, true, (12649/125000)⟩, ⟨137, false, (206733/500000)⟩, ⟨134, false, (708133/1000000)⟩, ⟨13, true, (118033/1000000)⟩, ⟨123, true, (330671/1000000)⟩, ⟨145, true, (291867/1000000)⟩, ⟨234, true, (330671/1000000)⟩, ⟨78, true, (393661/1000000)⟩, ⟨25, true, (102011/250000)⟩, ⟨27, true, (55511/250000)⟩, ⟨15, false, (62833/125000)⟩, ⟨569, false, (12399/25000)⟩, ⟨56, false, (313833/500000)⟩, ⟨278, false, (661531/1000000)⟩, ⟨37, false, (574521/1000000)⟩, ⟨136, true, (211769/1000000)⟩, ⟨27, false, (28771/62500)⟩, ⟨145, false, (229719/500000)⟩, ⟨358, false, (235136454677/500000000000)⟩, ⟨345, false, (235050171137/500000000000)⟩, ⟨258, false, (409963123771/500000000000)⟩, ⟨125, false, (77274532413/100000000000)⟩, ⟨248, false, (30257709957/50000000000)⟩, ⟨124, false, (5388052157/6250000000)⟩, ⟨58, false, (433699/500000)⟩, ⟨45, false, (8139260647/12500000000)⟩, ⟨38, false, (506191708037/1000000000000)⟩, ⟨35, false, (412723/500000)⟩, ⟨29, false, (5290267697/12500000000)⟩, ⟨28, false, (107805180211/200000000000)⟩, ⟨25, false, (25853438229/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (264949828863/500000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (270281/500000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (270281/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (264863545323/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 21, 22, 23, 25, 26, 28, 29, 30, 33, 35, 36, 37, 39, 41, 42, 45, 48, 52, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 66, [4, 6, 19, 58, 14], ⟨59, true, (148901/1000000)⟩⟩, ⟨.polynomial 68, [28, 62, 12, 68, 26], ⟨14, true, (81073/500000)⟩⟩, ⟨.polynomial 74, [29, 60, 75, 67, 36], ⟨139, true, (29969/250000)⟩⟩, ⟨.polynomial 51, [70, 27, 0, 64, 28], ⟨149, true, (159261/1000000)⟩⟩, ⟨.polynomial 52, [73, 43, 20, 70, 19], ⟨236, true, (149693/1000000)⟩⟩, ⟨.polynomial 75, [38, 12, 36, 17, 42], ⟨37, true, (76073/250000)⟩⟩, ⟨.polynomial 76, [0, 67, 17, 23, 31], ⟨47, true, (1259/8000)⟩⟩, ⟨.polynomial 70, [24, 66, 8, 68, 32], ⟨457, true, (54957/500000)⟩⟩]
def state26 : List Endpoint := [⟨457, true, (54957/500000)⟩, ⟨47, true, (1259/8000)⟩, ⟨37, true, (76073/250000)⟩, ⟨236, true, (149693/1000000)⟩, ⟨149, true, (159261/1000000)⟩, ⟨139, true, (29969/250000)⟩, ⟨14, true, (81073/500000)⟩, ⟨59, true, (148901/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 19, [13, 16, 82, 79, 52], ⟨38, true, (135391/1000000)⟩⟩, ⟨.polynomial 20, [83, 65, 81, 9, 31], ⟨568, true, (13569/100000)⟩⟩, ⟨.polynomial 71, [35, 59, 77, 85, 71, 86, 27], ⟨15, false, (59829/125000)⟩⟩, ⟨.polynomial 53, [20, 27, 40, 6, 76, 80, 37], ⟨256, true, (62287/200000)⟩⟩, ⟨.polynomial 22, [68, 88, 43, 76, 84, 13, 54], ⟨67, true, (209133/1000000)⟩⟩, ⟨.polynomial 23, [45, 74, 81, 11, 88, 83, 54], ⟨27, true, (224839/1000000)⟩⟩, ⟨.polynomial 77, [44, 73, 81, 82, 42, 6, 61], ⟨357, true, (68073/500000)⟩⟩, ⟨.polynomial 72, [93, 71, 27, 87, 1, 78, 53], ⟨268, true, (106813/1000000)⟩⟩]
def state27 : List Endpoint := [⟨268, true, (106813/1000000)⟩, ⟨357, true, (68073/500000)⟩, ⟨27, true, (224839/1000000)⟩, ⟨67, true, (209133/1000000)⟩, ⟨256, true, (62287/200000)⟩, ⟨15, false, (59829/125000)⟩, ⟨568, true, (13569/100000)⟩, ⟨38, true, (135391/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 28, [2, 91, 84], ⟨25, true, (410839/1000000)⟩⟩, ⟨.polynomial 78, [11, 92, 2], ⟨35, true, (266719/500000)⟩⟩, ⟨.polynomial 30, [11, 93, 10], ⟨45, true, (360289/1000000)⟩⟩, ⟨.polynomial 32, [6, 91, 75], ⟨78, true, (395133/1000000)⟩⟩, ⟨.polynomial 33, [15, 89, 86], ⟨234, true, (335693/1000000)⟩⟩, ⟨.polynomial 35, [9, 5, 11], ⟨258, true, (276969/500000)⟩⟩, ⟨.polynomial 59, [14, 83, 81], ⟨145, true, (147957/500000)⟩⟩, ⟨.polynomial 61, [39, 46], ⟨127, true, (23083/100000)⟩⟩]
def state28 : List Endpoint := [⟨127, true, (23083/100000)⟩, ⟨145, true, (147957/500000)⟩, ⟨258, true, (276969/500000)⟩, ⟨234, true, (335693/1000000)⟩, ⟨78, true, (395133/1000000)⟩, ⟨45, true, (360289/1000000)⟩, ⟨35, true, (266719/500000)⟩, ⟨25, true, (410839/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 37, [3], ⟨123, true, (335693/1000000)⟩⟩, ⟨.polynomial 38, [29], ⟨13, true, (121159/1000000)⟩⟩, ⟨.polynomial 39, [3], ⟨134, false, (352043/500000)⟩⟩, ⟨.polynomial 40, [36], ⟨135, false, (166977/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [82, 96, 103, 14, 2, 3, 0], ⟨137, false, (81993/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [83, 97, 104, 15, 32, 24, 93], ⟨367, true, (115153/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [84, 98, 105, 16, 104, 8], ⟨578, true, (179563/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [80, 23, 106, 24, 104, 27, 89], ⟨179, true, (102463/1000000)⟩⟩]
def state29 : List Endpoint := [⟨179, true, (102463/1000000)⟩, ⟨578, true, (179563/1000000)⟩, ⟨367, true, (115153/1000000)⟩, ⟨137, false, (81993/200000)⟩, ⟨135, false, (166977/250000)⟩, ⟨134, false, (352043/500000)⟩, ⟨13, true, (121159/1000000)⟩, ⟨123, true, (335693/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨179, true, (102463/1000000)⟩, ⟨578, true, (179563/1000000)⟩, ⟨367, true, (115153/1000000)⟩, ⟨137, false, (81993/200000)⟩, ⟨135, false, (166977/250000)⟩, ⟨134, false, (352043/500000)⟩, ⟨13, true, (121159/1000000)⟩, ⟨123, true, (335693/1000000)⟩, ⟨127, true, (23083/100000)⟩, ⟨145, true, (147957/500000)⟩, ⟨234, true, (335693/1000000)⟩, ⟨78, true, (395133/1000000)⟩, ⟨45, true, (360289/1000000)⟩, ⟨35, true, (266719/500000)⟩, ⟨25, true, (410839/1000000)⟩, ⟨268, true, (106813/1000000)⟩, ⟨27, true, (224839/1000000)⟩, ⟨67, true, (209133/1000000)⟩, ⟨256, true, (62287/200000)⟩, ⟨15, false, (59829/125000)⟩, ⟨38, true, (135391/1000000)⟩, ⟨457, true, (54957/500000)⟩, ⟨14, true, (81073/500000)⟩, ⟨59, true, (148901/1000000)⟩, ⟨235, true, (402517/1000000)⟩, ⟨15, true, (121159/1000000)⟩, ⟨345, true, (83023/250000)⟩, ⟨125, true, (51437/125000)⟩, ⟨456, true, (36523/250000)⟩, ⟨567, true, (108157/1000000)⟩, ⟨256, false, (121633/250000)⟩, ⟨26, false, (27677/62500)⟩, ⟨569, false, (12399/25000)⟩, ⟨56, false, (313833/500000)⟩, ⟨278, false, (661531/1000000)⟩, ⟨37, false, (574521/1000000)⟩, ⟨136, true, (211769/1000000)⟩, ⟨27, false, (28771/62500)⟩, ⟨145, false, (229719/500000)⟩, ⟨358, false, (235136454677/500000000000)⟩, ⟨345, false, (235050171137/500000000000)⟩, ⟨258, false, (409963123771/500000000000)⟩, ⟨125, false, (77274532413/100000000000)⟩, ⟨248, false, (30257709957/50000000000)⟩, ⟨124, false, (5388052157/6250000000)⟩, ⟨58, false, (433699/500000)⟩, ⟨45, false, (8139260647/12500000000)⟩, ⟨38, false, (506191708037/1000000000000)⟩, ⟨35, false, (412723/500000)⟩, ⟨29, false, (5290267697/12500000000)⟩, ⟨28, false, (107805180211/200000000000)⟩, ⟨25, false, (25853438229/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (264949828863/500000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (270281/500000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (270281/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 30, 31, 34, 36, 41, 42, 45, 50, 52, 53, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 2,6, true⟩, [33, 29, 17, 72, 31, 30], ⟨267, false, (203457/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [46, 2, 12, 73, 46], ⟨78, false, (118967/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [47, 3, 13, 74, 49, 41], ⟨378, false, (435557/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,2, true⟩, [1, 56, 72, 20, 40, 53], ⟨26, false, (442449/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, false⟩, [2, 57, 73, 21, 18, 69, 45], ⟨256, false, (484769/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [3, 58, 74, 22, 76, 6], ⟨568, true, (136577/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [49, 63, 21, 72, 20, 18, 77], ⟨56, true, (209671/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [50, 64, 22, 73, 72, 28, 8], ⟨567, true, (13661/125000)⟩⟩]
def state30 : List Endpoint := [⟨567, true, (13661/125000)⟩, ⟨56, true, (209671/500000)⟩, ⟨568, true, (136577/1000000)⟩, ⟨256, false, (484769/1000000)⟩, ⟨26, false, (442449/1000000)⟩, ⟨378, false, (435557/1000000)⟩, ⟨78, false, (118967/200000)⟩, ⟨267, false, (203457/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [50, 64, 16, 73, 18, 34, 72], ⟨347, true, (178807/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [49, 37, 70, 72, 15, 31, 34], ⟨16, true, (129267/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [50, 38, 71, 73, 17, 77, 37], ⟨126, true, (195609/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 4,1, true⟩, [51, 39, 72, 74, 16, 20], ⟨146, false, (366967/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [52, 40, 73, 75, 16, 50], ⟨156, false, (98907/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [10, 66, 73, 15, 39, 34, 72], ⟨456, true, (73831/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [52, 70, 72, 35, 24, 38, 21], ⟨237, true, (349219/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [47, 67, 69, 7, 40, 5, 85], ⟨17, true, (2627/25000)⟩⟩]
def state31 : List Endpoint := [⟨17, true, (2627/25000)⟩, ⟨237, true, (349219/1000000)⟩, ⟨456, true, (73831/500000)⟩, ⟨156, false, (98907/200000)⟩, ⟨146, false, (366967/1000000)⟩, ⟨126, true, (195609/500000)⟩, ⟨16, true, (129267/1000000)⟩, ⟨347, true, (178807/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 43, [81, 24, 72], ⟨125, true, (41683/100000)⟩⟩, ⟨.polynomial 63, [35, 32, 11], ⟨258, true, (22193/40000)⟩⟩, ⟨.polynomial 44, [81, 79, 4], ⟨345, true, (166831/500000)⟩⟩, ⟨.polynomial 45, [80, 79, 13], ⟨358, true, (322577/1000000)⟩⟩, ⟨.polynomial 73, [22, 80, 73], ⟨378, true, (301153/1000000)⟩⟩, ⟨.polynomial 65, [13, 75, 73], ⟨569, true, (36911/125000)⟩⟩, ⟨.polynomial 3, [96, 93, 36, 42, 70], ⟨28, true, (18197/125000)⟩⟩, ⟨.polynomial 46, [37, 93, 96, 46, 72], ⟨15, true, (122999/1000000)⟩⟩]
def state32 : List Endpoint := [⟨15, true, (122999/1000000)⟩, ⟨28, true, (18197/125000)⟩, ⟨569, true, (36911/125000)⟩, ⟨378, true, (301153/1000000)⟩, ⟨358, true, (322577/1000000)⟩, ⟨345, true, (166831/500000)⟩, ⟨258, true, (22193/40000)⟩, ⟨125, true, (41683/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 47, [34, 86, 31, 5, 29], ⟨235, true, (411727/1000000)⟩⟩, ⟨.polynomial 13, [97, 7, 96, 90, 76], ⟨578, true, (17969/100000)⟩⟩, ⟨.polynomial 66, [2, 4, 19, 81, 13], ⟨59, true, (76151/500000)⟩⟩, ⟨.polynomial 67, [100, 91, 49, 34, 71], ⟨13, true, (121453/1000000)⟩⟩, ⟨.polynomial 68, [0, 86, 12, 92, 31], ⟨14, true, (33221/200000)⟩⟩, ⟨.polynomial 74, [1, 84, 99, 91, 48], ⟨139, true, (791/6250)⟩⟩, ⟨.polynomial 51, [94, 30, 0, 88, 33], ⟨149, true, (163813/1000000)⟩⟩, ⟨.polynomial 52, [97, 67, 20, 94, 19], ⟨236, true, (76407/500000)⟩⟩]
def state33 : List Endpoint := [⟨236, true, (76407/500000)⟩, ⟨149, true, (163813/1000000)⟩, ⟨139, true, (791/6250)⟩, ⟨14, true, (33221/200000)⟩, ⟨13, true, (121453/1000000)⟩, ⟨59, true, (76151/500000)⟩, ⟨578, true, (17969/100000)⟩, ⟨235, true, (411727/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨236, true, (76407/500000)⟩, ⟨149, true, (163813/1000000)⟩, ⟨14, true, (33221/200000)⟩, ⟨59, true, (76151/500000)⟩, ⟨578, true, (17969/100000)⟩, ⟨235, true, (411727/1000000)⟩, ⟨15, true, (122999/1000000)⟩, ⟨28, true, (18197/125000)⟩, ⟨378, true, (301153/1000000)⟩, ⟨358, true, (322577/1000000)⟩, ⟨345, true, (166831/500000)⟩, ⟨125, true, (41683/100000)⟩, ⟨17, true, (2627/25000)⟩, ⟨237, true, (349219/1000000)⟩, ⟨456, true, (73831/500000)⟩, ⟨126, true, (195609/500000)⟩, ⟨347, true, (178807/500000)⟩, ⟨567, true, (13661/125000)⟩, ⟨256, false, (484769/1000000)⟩, ⟨26, false, (442449/1000000)⟩, ⟨78, false, (118967/200000)⟩, ⟨267, false, (203457/500000)⟩, ⟨137, false, (81993/200000)⟩, ⟨134, false, (352043/500000)⟩, ⟨123, true, (335693/1000000)⟩, ⟨145, true, (147957/500000)⟩, ⟨234, true, (335693/1000000)⟩, ⟨78, true, (395133/1000000)⟩, ⟨35, true, (266719/500000)⟩, ⟨25, true, (410839/1000000)⟩, ⟨27, true, (224839/1000000)⟩, ⟨569, false, (12399/25000)⟩, ⟨56, false, (313833/500000)⟩, ⟨278, false, (661531/1000000)⟩, ⟨37, false, (574521/1000000)⟩, ⟨136, true, (211769/1000000)⟩, ⟨27, false, (28771/62500)⟩, ⟨145, false, (229719/500000)⟩, ⟨358, false, (235136454677/500000000000)⟩, ⟨345, false, (235050171137/500000000000)⟩, ⟨258, false, (409963123771/500000000000)⟩, ⟨125, false, (77274532413/100000000000)⟩, ⟨248, false, (30257709957/50000000000)⟩, ⟨124, false, (5388052157/6250000000)⟩, ⟨58, false, (433699/500000)⟩, ⟨45, false, (8139260647/12500000000)⟩, ⟨38, false, (506191708037/1000000000000)⟩, ⟨35, false, (412723/500000)⟩, ⟨29, false, (5290267697/12500000000)⟩, ⟨28, false, (107805180211/200000000000)⟩, ⟨25, false, (25853438229/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (264949828863/500000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (270281/500000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (270281/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 3, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 21, 23, 24, 27, 28, 30, 31, 35, 37, 39, 41, 42, 43, 45, 46, 48, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 75, [30, 8, 27, 13, 33], ⟨37, true, (310943/1000000)⟩⟩, ⟨.polynomial 76, [0, 58, 13, 17, 23], ⟨47, true, (81099/500000)⟩⟩, ⟨.polynomial 79, [15, 6, 66, 10, 35], ⟨357, true, (68597/500000)⟩⟩, ⟨.polynomial 70, [19, 58, 0, 60, 25], ⟨457, true, (56123/500000)⟩⟩, ⟨.polynomial 19, [11, 13, 74, 71, 44], ⟨38, true, (135989/1000000)⟩⟩, ⟨.polynomial 20, [75, 57, 73, 9, 25], ⟨568, true, (136597/1000000)⟩⟩, ⟨.polynomial 71, [28, 51, 69, 77, 63, 34, 22], ⟨15, false, (467161/1000000)⟩⟩, ⟨.polynomial 53, [17, 22, 32, 7, 68, 72, 30], ⟨256, true, (319613/1000000)⟩⟩]
def state34 : List Endpoint := [⟨256, true, (319613/1000000)⟩, ⟨15, false, (467161/1000000)⟩, ⟨568, true, (136597/1000000)⟩, ⟨38, true, (135989/1000000)⟩, ⟨457, true, (56123/500000)⟩, ⟨357, true, (68597/500000)⟩, ⟨47, true, (81099/500000)⟩, ⟨37, true, (310943/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 22, [60, 36, 35, 68, 76, 5, 46], ⟨67, true, (210763/1000000)⟩⟩, ⟨.polynomial 80, [38, 68, 79, 9, 16, 69, 49], ⟨36, true, (38491/200000)⟩⟩, ⟨.polynomial 23, [39, 67, 74, 12, 81, 76, 47], ⟨27, true, (113103/500000)⟩⟩, ⟨.polynomial 77, [37, 66, 74, 75, 35, 7, 54], ⟨357, true, (34559/250000)⟩⟩, ⟨.polynomial 72, [85, 64, 25, 80, 1, 71, 46], ⟨268, true, (541/5000)⟩⟩, ⟨.polynomial 28, [2, 84, 77], ⟨25, true, (206103/500000)⟩⟩, ⟨.polynomial 78, [13, 85, 2], ⟨35, true, (542179/1000000)⟩⟩, ⟨.polynomial 30, [13, 86, 11], ⟨45, true, (91861/250000)⟩⟩]
def state35 : List Endpoint := [⟨45, true, (91861/250000)⟩, ⟨35, true, (542179/1000000)⟩, ⟨25, true, (206103/500000)⟩, ⟨268, true, (541/5000)⟩, ⟨357, true, (34559/250000)⟩, ⟨27, true, (113103/500000)⟩, ⟨36, true, (38491/200000)⟩, ⟨67, true, (210763/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 32, [7, 84, 68], ⟨78, true, (396763/1000000)⟩⟩, ⟨.polynomial 33, [17, 82, 79], ⟨234, true, (169407/500000)⟩⟩, ⟨.polynomial 35, [10, 5, 12], ⟨258, true, (56441/100000)⟩⟩, ⟨.polynomial 59, [15, 76, 74], ⟨145, true, (149123/500000)⟩⟩, ⟨.polynomial 61, [35, 41], ⟨127, true, (47121/200000)⟩⟩, ⟨.polynomial 37, [3], ⟨123, true, (169407/500000)⟩⟩, ⟨.polynomial 38, [28], ⟨13, true, (122999/1000000)⟩⟩, ⟨.polynomial 39, [3], ⟨134, false, (350877/500000)⟩⟩]
def state36 : List Endpoint := [⟨134, false, (350877/500000)⟩, ⟨13, true, (122999/1000000)⟩, ⟨123, true, (169407/500000)⟩, ⟨127, true, (47121/200000)⟩, ⟨145, true, (149123/500000)⟩, ⟨258, true, (56441/100000)⟩, ⟨234, true, (169407/500000)⟩, ⟨78, true, (396763/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 40, [34], ⟨135, false, (333169/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [75, 89, 96, 14, 2, 3, 0], ⟨137, false, (408133/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [76, 90, 97, 15, 16, 26, 86], ⟨367, true, (28979/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [77, 91, 98, 16, 97, 8], ⟨578, true, (18107/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [73, 24, 99, 26, 97, 29, 82], ⟨179, true, (103113/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,6, true⟩, [61, 46, 20, 100, 48, 47], ⟨267, false, (202787/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [74, 2, 13, 101, 74], ⟨78, false, (37083/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [75, 3, 14, 102, 77, 69], ⟨378, false, (43549/100000)⟩⟩]
def state37 : List Endpoint := [⟨378, false, (43549/100000)⟩, ⟨78, false, (37083/62500)⟩, ⟨267, false, (202787/500000)⟩, ⟨179, true, (103113/1000000)⟩, ⟨578, true, (18107/100000)⟩, ⟨367, true, (28979/250000)⟩, ⟨137, false, (408133/1000000)⟩, ⟨135, false, (333169/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,2, true⟩, [1, 84, 100, 23, 68, 81], ⟨26, false, (110551/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, false⟩, [2, 85, 101, 24, 19, 97, 73], ⟨256, false, (60463/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [3, 86, 102, 25, 104, 6], ⟨568, true, (137161/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [77, 91, 22, 100, 21, 19, 105], ⟨56, true, (106127/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [78, 92, 23, 101, 100, 32, 8], ⟨567, true, (4399/40000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [78, 92, 16, 101, 19, 47, 100], ⟨347, true, (179591/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [77, 52, 98, 100, 15, 40, 44], ⟨16, true, (65763/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [78, 53, 99, 101, 17, 105, 50], ⟨126, true, (394159/1000000)⟩⟩]
def state38 : List Endpoint := [⟨126, true, (394159/1000000)⟩, ⟨16, true, (65763/500000)⟩, ⟨347, true, (179591/500000)⟩, ⟨567, true, (4399/40000)⟩, ⟨56, true, (106127/250000)⟩, ⟨568, true, (137161/1000000)⟩, ⟨256, false, (60463/125000)⟩, ⟨26, false, (110551/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨126, true, (394159/1000000)⟩, ⟨16, true, (65763/500000)⟩, ⟨347, true, (179591/500000)⟩, ⟨567, true, (4399/40000)⟩, ⟨56, true, (106127/250000)⟩, ⟨568, true, (137161/1000000)⟩, ⟨256, false, (60463/125000)⟩, ⟨26, false, (110551/250000)⟩, ⟨378, false, (43549/100000)⟩, ⟨78, false, (37083/62500)⟩, ⟨267, false, (202787/500000)⟩, ⟨179, true, (103113/1000000)⟩, ⟨367, true, (28979/250000)⟩, ⟨137, false, (408133/1000000)⟩, ⟨135, false, (333169/500000)⟩, ⟨134, false, (350877/500000)⟩, ⟨123, true, (169407/500000)⟩, ⟨127, true, (47121/200000)⟩, ⟨145, true, (149123/500000)⟩, ⟨234, true, (169407/500000)⟩, ⟨78, true, (396763/1000000)⟩, ⟨35, true, (542179/1000000)⟩, ⟨25, true, (206103/500000)⟩, ⟨268, true, (541/5000)⟩, ⟨27, true, (113103/500000)⟩, ⟨256, true, (319613/1000000)⟩, ⟨15, false, (467161/1000000)⟩, ⟨38, true, (135989/1000000)⟩, ⟨457, true, (56123/500000)⟩, ⟨14, true, (33221/200000)⟩, ⟨59, true, (76151/500000)⟩, ⟨235, true, (411727/1000000)⟩, ⟨15, true, (122999/1000000)⟩, ⟨345, true, (166831/500000)⟩, ⟨456, true, (73831/500000)⟩, ⟨569, false, (12399/25000)⟩, ⟨56, false, (313833/500000)⟩, ⟨278, false, (661531/1000000)⟩, ⟨37, false, (574521/1000000)⟩, ⟨136, true, (211769/1000000)⟩, ⟨27, false, (28771/62500)⟩, ⟨145, false, (229719/500000)⟩, ⟨358, false, (235136454677/500000000000)⟩, ⟨345, false, (235050171137/500000000000)⟩, ⟨258, false, (409963123771/500000000000)⟩, ⟨125, false, (77274532413/100000000000)⟩, ⟨248, false, (30257709957/50000000000)⟩, ⟨124, false, (5388052157/6250000000)⟩, ⟨58, false, (433699/500000)⟩, ⟨45, false, (8139260647/12500000000)⟩, ⟨38, false, (506191708037/1000000000000)⟩, ⟨35, false, (412723/500000)⟩, ⟨29, false, (5290267697/12500000000)⟩, ⟨28, false, (107805180211/200000000000)⟩, ⟨25, false, (25853438229/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (264949828863/500000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (270281/500000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (270281/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 22, 23, 25, 26, 27, 29, 32, 33, 35, 36, 42, 43, 45, 46, 50, 54, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 4,1, true⟩, [43, 34, 64, 66, 15, 18], ⟨146, false, (45637/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [44, 35, 65, 67, 15, 42], ⟨156, false, (246793/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [10, 58, 65, 14, 35, 30, 64], ⟨456, true, (18563/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [44, 62, 64, 31, 22, 34, 19], ⟨237, true, (353573/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [39, 59, 61, 7, 36, 5, 77], ⟨17, true, (105849/1000000)⟩⟩, ⟨.polynomial 43, [73, 22, 64], ⟨125, true, (84321/200000)⟩⟩, ⟨.polynomial 63, [31, 29, 11], ⟨258, true, (282487/500000)⟩⟩, ⟨.polynomial 44, [73, 71, 4], ⟨345, true, (41813/125000)⟩⟩]
def state39 : List Endpoint := [⟨345, true, (41813/125000)⟩, ⟨258, true, (282487/500000)⟩, ⟨125, true, (84321/200000)⟩, ⟨17, true, (105849/1000000)⟩, ⟨237, true, (353573/1000000)⟩, ⟨456, true, (18563/125000)⟩, ⟨156, false, (246793/500000)⟩, ⟨146, false, (45637/125000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 45, [72, 71, 13], ⟨358, true, (323161/1000000)⟩⟩, ⟨.polynomial 73, [21, 72, 65], ⟨378, true, (75479/250000)⟩⟩, ⟨.polynomial 65, [13, 67, 65], ⟨569, true, (11839/40000)⟩⟩, ⟨.polynomial 3, [88, 85, 33, 38, 62], ⟨28, true, (146099/1000000)⟩⟩, ⟨.polynomial 46, [34, 85, 88, 42, 64], ⟨15, true, (62023/500000)⟩⟩, ⟨.polynomial 47, [32, 78, 29, 5, 28], ⟨235, true, (208671/500000)⟩⟩, ⟨.polynomial 13, [89, 7, 88, 82, 68], ⟨578, true, (181151/1000000)⟩⟩, ⟨.polynomial 66, [2, 4, 19, 73, 13], ⟨59, true, (154367/1000000)⟩⟩]
def state40 : List Endpoint := [⟨59, true, (154367/1000000)⟩, ⟨578, true, (181151/1000000)⟩, ⟨235, true, (208671/500000)⟩, ⟨15, true, (62023/500000)⟩, ⟨28, true, (146099/1000000)⟩, ⟨569, true, (11839/40000)⟩, ⟨378, true, (75479/250000)⟩, ⟨358, true, (323161/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 67, [92, 83, 45, 32, 63], ⟨13, true, (30899/250000)⟩⟩, ⟨.polynomial 68, [0, 78, 12, 84, 30], ⟨14, true, (168357/1000000)⟩⟩, ⟨.polynomial 74, [1, 76, 91, 83, 44], ⟨139, true, (65047/500000)⟩⟩, ⟨.polynomial 51, [86, 30, 0, 80, 32], ⟨149, true, (83107/500000)⟩⟩, ⟨.polynomial 52, [89, 59, 20, 86, 19], ⟨236, true, (77173/500000)⟩⟩, ⟨.polynomial 75, [45, 11, 41, 17, 58], ⟨37, true, (157649/500000)⟩⟩, ⟨.polynomial 76, [0, 83, 17, 24, 35], ⟨47, true, (164999/1000000)⟩⟩, ⟨.polynomial 79, [19, 8, 91, 13, 60], ⟨357, true, (27853/200000)⟩⟩]
def state41 : List Endpoint := [⟨357, true, (27853/200000)⟩, ⟨47, true, (164999/1000000)⟩, ⟨37, true, (157649/500000)⟩, ⟨236, true, (77173/500000)⟩, ⟨149, true, (83107/500000)⟩, ⟨139, true, (65047/500000)⟩, ⟨14, true, (168357/1000000)⟩, ⟨13, true, (30899/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 70, [26, 83, 0, 85, 37], ⟨457, true, (113579/1000000)⟩⟩, ⟨.polynomial 19, [13, 16, 99, 96, 69], ⟨38, true, (136299/1000000)⟩⟩, ⟨.polynomial 20, [100, 82, 98, 11, 35], ⟨568, true, (137173/1000000)⟩⟩, ⟨.polynomial 71, [40, 76, 94, 102, 88, 48, 29], ⟨15, false, (459537/1000000)⟩⟩, ⟨.polynomial 53, [20, 28, 46, 7, 93, 97, 43], ⟨256, true, (64741/200000)⟩⟩, ⟨.polynomial 22, [85, 50, 49, 93, 101, 5, 71], ⟨67, true, (213223/1000000)⟩⟩, ⟨.polynomial 80, [52, 93, 104, 9, 18, 94, 74], ⟨36, true, (96983/500000)⟩⟩, ⟨.polynomial 23, [53, 92, 99, 13, 106, 101, 72], ⟨27, true, (226939/1000000)⟩⟩]
def state42 : List Endpoint := [⟨27, true, (226939/1000000)⟩, ⟨36, true, (96983/500000)⟩, ⟨67, true, (213223/1000000)⟩, ⟨256, true, (64741/200000)⟩, ⟨15, false, (459537/1000000)⟩, ⟨568, true, (137173/1000000)⟩, ⟨38, true, (136299/1000000)⟩, ⟨457, true, (113579/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨27, true, (226939/1000000)⟩, ⟨36, true, (96983/500000)⟩, ⟨67, true, (213223/1000000)⟩, ⟨256, true, (64741/200000)⟩, ⟨15, false, (459537/1000000)⟩, ⟨568, true, (137173/1000000)⟩, ⟨38, true, (136299/1000000)⟩, ⟨457, true, (113579/1000000)⟩, ⟨47, true, (164999/1000000)⟩, ⟨37, true, (157649/500000)⟩, ⟨236, true, (77173/500000)⟩, ⟨149, true, (83107/500000)⟩, ⟨14, true, (168357/1000000)⟩, ⟨59, true, (154367/1000000)⟩, ⟨235, true, (208671/500000)⟩, ⟨15, true, (62023/500000)⟩, ⟨28, true, (146099/1000000)⟩, ⟨345, true, (41813/125000)⟩, ⟨125, true, (84321/200000)⟩, ⟨237, true, (353573/1000000)⟩, ⟨456, true, (18563/125000)⟩, ⟨126, true, (394159/1000000)⟩, ⟨567, true, (4399/40000)⟩, ⟨256, false, (60463/125000)⟩, ⟨26, false, (110551/250000)⟩, ⟨267, false, (202787/500000)⟩, ⟨123, true, (169407/500000)⟩, ⟨234, true, (169407/500000)⟩, ⟨25, true, (206103/500000)⟩, ⟨569, false, (12399/25000)⟩, ⟨56, false, (313833/500000)⟩, ⟨278, false, (661531/1000000)⟩, ⟨37, false, (574521/1000000)⟩, ⟨136, true, (211769/1000000)⟩, ⟨27, false, (28771/62500)⟩, ⟨145, false, (229719/500000)⟩, ⟨358, false, (235136454677/500000000000)⟩, ⟨345, false, (235050171137/500000000000)⟩, ⟨258, false, (409963123771/500000000000)⟩, ⟨125, false, (77274532413/100000000000)⟩, ⟨248, false, (30257709957/50000000000)⟩, ⟨124, false, (5388052157/6250000000)⟩, ⟨58, false, (433699/500000)⟩, ⟨45, false, (8139260647/12500000000)⟩, ⟨38, false, (506191708037/1000000000000)⟩, ⟨35, false, (412723/500000)⟩, ⟨29, false, (5290267697/12500000000)⟩, ⟨28, false, (107805180211/200000000000)⟩, ⟨25, false, (25853438229/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (264949828863/500000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (270281/500000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (270281/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 16, 18, 19, 20, 24, 26, 28, 29, 32, 35, 38, 39, 42, 48, 51, 54, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 24, [28, 54, 68, 63, 16, 20, 38], ⟨46, true, (37983/250000)⟩⟩, ⟨.polynomial 77, [28, 54, 62, 63, 27, 8, 42], ⟨357, true, (139503/1000000)⟩⟩, ⟨.polynomial 72, [73, 52, 21, 68, 2, 59, 34], ⟨268, true, (3407/31250)⟩⟩, ⟨.polynomial 28, [3, 72, 65], ⟨25, true, (412939/1000000)⟩⟩, ⟨.polynomial 29, [5, 3, 64], ⟨34, true, (219449/500000)⟩⟩, ⟨.polynomial 78, [14, 74, 3], ⟨35, true, (547801/1000000)⟩⟩, ⟨.polynomial 30, [14, 75, 13], ⟨45, true, (185789/500000)⟩⟩, ⟨.polynomial 32, [9, 73, 57], ⟨78, true, (399223/1000000)⟩⟩]
def state43 : List Endpoint := [⟨78, true, (399223/1000000)⟩, ⟨45, true, (185789/500000)⟩, ⟨35, true, (547801/1000000)⟩, ⟨34, true, (219449/500000)⟩, ⟨25, true, (412939/1000000)⟩, ⟨268, true, (3407/31250)⟩, ⟨357, true, (139503/1000000)⟩, ⟨46, true, (37983/250000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 33, [18, 71, 68], ⟨234, true, (170173/500000)⟩⟩, ⟨.polynomial 35, [12, 6, 14], ⟨258, true, (284951/500000)⟩⟩, ⟨.polynomial 59, [17, 65, 63], ⟨145, true, (299579/1000000)⟩⟩, ⟨.polynomial 61, [32, 36], ⟨127, true, (59473/250000)⟩⟩, ⟨.polynomial 37, [3], ⟨123, true, (170173/500000)⟩⟩, ⟨.polynomial 38, [28], ⟨13, true, (62023/500000)⟩⟩, ⟨.polynomial 39, [3], ⟨134, false, (700421/1000000)⟩⟩, ⟨.polynomial 40, [32], ⟨135, false, (83187/125000)⟩⟩]
def state44 : List Endpoint := [⟨135, false, (83187/125000)⟩, ⟨134, false, (700421/1000000)⟩, ⟨13, true, (62023/500000)⟩, ⟨123, true, (170173/500000)⟩, ⟨127, true, (59473/250000)⟩, ⟨145, true, (299579/1000000)⟩, ⟨258, true, (284951/500000)⟩, ⟨234, true, (170173/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [64, 78, 85, 16, 2, 3, 0], ⟨137, false, (203581/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [65, 79, 86, 17, 18, 27, 75], ⟨367, true, (58177/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [66, 80, 87, 18, 86, 8], ⟨578, true, (9093/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [62, 26, 88, 27, 86, 30, 71], ⟨179, true, (3233/31250)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,6, true⟩, [50, 42, 22, 89, 44, 43], ⟨267, false, (101191/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [63, 2, 13, 90, 63], ⟨78, false, (296269/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [64, 3, 14, 91, 66, 58], ⟨378, false, (108847/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,2, true⟩, [1, 73, 89, 25, 57, 70], ⟨26, false, (17683/40000)⟩⟩]
def state45 : List Endpoint := [⟨26, false, (17683/40000)⟩, ⟨378, false, (108847/250000)⟩, ⟨78, false, (296269/500000)⟩, ⟨267, false, (101191/250000)⟩, ⟨179, true, (3233/31250)⟩, ⟨578, true, (9093/50000)⟩, ⟨367, true, (58177/500000)⟩, ⟨137, false, (203581/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,5, false⟩, [2, 74, 90, 26, 20, 86, 62], ⟨256, false, (483141/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [3, 75, 91, 27, 93, 6], ⟨568, true, (137467/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [66, 80, 23, 89, 22, 19, 94], ⟨56, true, (106871/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [67, 81, 24, 90, 89, 34, 8], ⟨567, true, (110363/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [67, 81, 16, 90, 19, 45, 89], ⟨347, true, (180003/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [66, 49, 87, 89, 24, 23], ⟨36, true, (97599/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [67, 50, 88, 90, 16, 42, 45], ⟨16, true, (33203/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [68, 51, 89, 91, 18, 95, 49], ⟨126, true, (39603/100000)⟩⟩]
def state46 : List Endpoint := [⟨126, true, (39603/100000)⟩, ⟨16, true, (33203/250000)⟩, ⟨36, true, (97599/500000)⟩, ⟨347, true, (180003/500000)⟩, ⟨567, true, (110363/1000000)⟩, ⟨56, true, (106871/250000)⟩, ⟨568, true, (137467/1000000)⟩, ⟨256, false, (483141/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 4,1, true⟩, [69, 52, 90, 92, 17, 21], ⟨146, false, (364027/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [70, 53, 91, 93, 17, 68], ⟨156, false, (493077/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [11, 84, 91, 16, 51, 41, 90], ⟨456, true, (148981/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [70, 88, 90, 42, 26, 49, 22], ⟨237, true, (355931/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [65, 85, 87, 8, 51, 5, 103], ⟨17, true, (53143/500000)⟩⟩, ⟨.polynomial 41, [7, 36, 97], ⟨34, true, (44013/100000)⟩⟩, ⟨.polynomial 43, [100, 26, 91], ⟨125, true, (105973/250000)⟩⟩, ⟨.polynomial 63, [42, 36, 13], ⟨258, true, (142549/250000)⟩⟩]
def state47 : List Endpoint := [⟨258, true, (142549/250000)⟩, ⟨125, true, (105973/250000)⟩, ⟨34, true, (44013/100000)⟩, ⟨17, true, (53143/500000)⟩, ⟨237, true, (355931/1000000)⟩, ⟨456, true, (148981/1000000)⟩, ⟨156, false, (493077/1000000)⟩, ⟨146, false, (364027/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨258, true, (142549/250000)⟩, ⟨125, true, (105973/250000)⟩, ⟨34, true, (44013/100000)⟩, ⟨17, true, (53143/500000)⟩, ⟨237, true, (355931/1000000)⟩, ⟨456, true, (148981/1000000)⟩, ⟨156, false, (493077/1000000)⟩, ⟨146, false, (364027/1000000)⟩, ⟨126, true, (39603/100000)⟩, ⟨347, true, (180003/500000)⟩, ⟨567, true, (110363/1000000)⟩, ⟨56, true, (106871/250000)⟩, ⟨256, false, (483141/1000000)⟩, ⟨26, false, (17683/40000)⟩, ⟨78, false, (296269/500000)⟩, ⟨267, false, (101191/250000)⟩, ⟨179, true, (3233/31250)⟩, ⟨367, true, (58177/500000)⟩, ⟨137, false, (203581/500000)⟩, ⟨134, false, (700421/1000000)⟩, ⟨123, true, (170173/500000)⟩, ⟨145, true, (299579/1000000)⟩, ⟨234, true, (170173/500000)⟩, ⟨78, true, (399223/1000000)⟩, ⟨35, true, (547801/1000000)⟩, ⟨25, true, (412939/1000000)⟩, ⟨27, true, (226939/1000000)⟩, ⟨15, false, (459537/1000000)⟩, ⟨38, true, (136299/1000000)⟩, ⟨14, true, (168357/1000000)⟩, ⟨59, true, (154367/1000000)⟩, ⟨569, false, (12399/25000)⟩, ⟨278, false, (661531/1000000)⟩, ⟨37, false, (574521/1000000)⟩, ⟨136, true, (211769/1000000)⟩, ⟨27, false, (28771/62500)⟩, ⟨145, false, (229719/500000)⟩, ⟨358, false, (235136454677/500000000000)⟩, ⟨345, false, (235050171137/500000000000)⟩, ⟨258, false, (409963123771/500000000000)⟩, ⟨125, false, (77274532413/100000000000)⟩, ⟨248, false, (30257709957/50000000000)⟩, ⟨124, false, (5388052157/6250000000)⟩, ⟨58, false, (433699/500000)⟩, ⟨45, false, (8139260647/12500000000)⟩, ⟨38, false, (506191708037/1000000000000)⟩, ⟨35, false, (412723/500000)⟩, ⟨29, false, (5290267697/12500000000)⟩, ⟨28, false, (107805180211/200000000000)⟩, ⟨25, false, (25853438229/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (264949828863/500000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (270281/500000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (270281/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 15, 16, 18, 19, 20, 22, 23, 25, 27, 29, 31, 32, 34, 36, 40, 44, 46, 52, 53, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 44, [61, 59, 5], ⟨345, true, (334981/1000000)⟩⟩, ⟨.polynomial 73, [18, 59, 52], ⟨378, true, (151177/500000)⟩⟩, ⟨.polynomial 65, [12, 54, 52], ⟨569, true, (296363/1000000)⟩⟩, ⟨.polynomial 3, [75, 72, 28, 31, 49], ⟨28, true, (1171/8000)⟩⟩, ⟨.polynomial 46, [29, 72, 75, 34, 51], ⟨15, true, (124661/1000000)⟩⟩, ⟨.polynomial 7, [7, 64, 29, 66, 43], ⟨36, true, (97721/500000)⟩⟩, ⟨.polynomial 47, [28, 66, 26, 5, 25], ⟨235, true, (420259/1000000)⟩⟩, ⟨.polynomial 13, [77, 7, 76, 70, 56], ⟨578, true, (90951/500000)⟩⟩]
def state48 : List Endpoint := [⟨578, true, (90951/500000)⟩, ⟨235, true, (420259/1000000)⟩, ⟨36, true, (97721/500000)⟩, ⟨15, true, (124661/1000000)⟩, ⟨28, true, (1171/8000)⟩, ⟨569, true, (296363/1000000)⟩, ⟨378, true, (151177/500000)⟩, ⟨345, true, (334981/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 66, [3, 5, 19, 61, 14], ⟨59, true, (31111/200000)⟩⟩, ⟨.polynomial 67, [80, 71, 38, 29, 51], ⟨13, true, (6239/50000)⟩⟩, ⟨.polynomial 68, [0, 66, 13, 72, 28], ⟨14, true, (169609/1000000)⟩⟩, ⟨.polynomial 74, [1, 64, 79, 71, 38], ⟨139, true, (33123/250000)⟩⟩, ⟨.polynomial 51, [74, 28, 0, 68, 30], ⟨149, true, (83807/500000)⟩⟩, ⟨.polynomial 52, [77, 47, 21, 74, 20], ⟨236, true, (155277/1000000)⟩⟩, ⟨.polynomial 75, [40, 12, 37, 18, 46], ⟨37, true, (318521/1000000)⟩⟩, ⟨.polynomial 76, [0, 71, 18, 24, 33], ⟨47, true, (166729/1000000)⟩⟩]
def state49 : List Endpoint := [⟨47, true, (166729/1000000)⟩, ⟨37, true, (318521/1000000)⟩, ⟨236, true, (155277/1000000)⟩, ⟨149, true, (83807/500000)⟩, ⟨139, true, (33123/250000)⟩, ⟨14, true, (169609/1000000)⟩, ⟨13, true, (6239/50000)⟩, ⟨59, true, (31111/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 79, [20, 8, 79, 14, 48], ⟨357, true, (17547/125000)⟩⟩, ⟨.polynomial 70, [26, 71, 0, 73, 35], ⟨457, true, (28573/250000)⟩⟩, ⟨.polynomial 20, [87, 69, 85, 10, 32], ⟨568, true, (68737/500000)⟩⟩, ⟨.polynomial 71, [37, 63, 81, 89, 75, 43, 28], ⟨15, false, (113819/250000)⟩⟩, ⟨.polynomial 53, [19, 28, 41, 6, 80, 84, 39], ⟨256, true, (10193/31250)⟩⟩, ⟨.polynomial 22, [72, 45, 44, 80, 88, 4, 58], ⟨67, true, (215041/1000000)⟩⟩, ⟨.polynomial 23, [47, 78, 85, 11, 92, 87, 58], ⟨27, true, (227341/1000000)⟩⟩, ⟨.polynomial 24, [48, 78, 92, 87, 19, 28, 62], ⟨46, true, (3043/20000)⟩⟩]
def state50 : List Endpoint := [⟨46, true, (3043/20000)⟩, ⟨27, true, (227341/1000000)⟩, ⟨67, true, (215041/1000000)⟩, ⟨256, true, (10193/31250)⟩, ⟨15, false, (113819/250000)⟩, ⟨568, true, (68737/500000)⟩, ⟨457, true, (28573/250000)⟩, ⟨357, true, (17547/125000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 81, [96, 5, 90, 35, 20, 83, 36], ⟨38, true, (34231/250000)⟩⟩, ⟨.polynomial 72, [97, 76, 29, 92, 2, 83, 58], ⟨268, true, (10947/100000)⟩⟩, ⟨.polynomial 28, [3, 96, 89], ⟨25, true, (413341/1000000)⟩⟩, ⟨.polynomial 29, [21, 3, 88], ⟨34, true, (27537/62500)⟩⟩, ⟨.polynomial 78, [13, 98, 11], ⟨35, true, (551897/1000000)⟩⟩, ⟨.polynomial 30, [13, 99, 11], ⟨45, true, (374021/1000000)⟩⟩, ⟨.polynomial 32, [8, 97, 81], ⟨78, true, (401041/1000000)⟩⟩, ⟨.polynomial 33, [17, 95, 92], ⟨234, true, (341277/1000000)⟩⟩]
def state51 : List Endpoint := [⟨234, true, (341277/1000000)⟩, ⟨78, true, (401041/1000000)⟩, ⟨45, true, (374021/1000000)⟩, ⟨35, true, (551897/1000000)⟩, ⟨34, true, (27537/62500)⟩, ⟨25, true, (413341/1000000)⟩, ⟨268, true, (10947/100000)⟩, ⟨38, true, (34231/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 35, [11, 6, 13], ⟨258, true, (1791/3125)⟩⟩, ⟨.polynomial 59, [15, 89, 87], ⟨145, true, (75073/250000)⟩⟩, ⟨.polynomial 61, [42, 49], ⟨127, true, (47867/200000)⟩⟩, ⟨.polynomial 37, [3], ⟨123, true, (341277/1000000)⟩⟩, ⟨.polynomial 39, [2], ⟨134, false, (174927/250000)⟩⟩, ⟨.polynomial 40, [36], ⟨135, false, (665019/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [87, 101, 108, 15, 28, 2, 0], ⟨137, false, (406583/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [88, 102, 109, 16, 33, 25, 98], ⟨367, true, (116701/1000000)⟩⟩]
def state52 : List Endpoint := [⟨367, true, (116701/1000000)⟩, ⟨137, false, (406583/1000000)⟩, ⟨135, false, (665019/1000000)⟩, ⟨134, false, (174927/250000)⟩, ⟨123, true, (341277/1000000)⟩, ⟨127, true, (47867/200000)⟩, ⟨145, true, (75073/250000)⟩, ⟨258, true, (1791/3125)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨367, true, (116701/1000000)⟩, ⟨137, false, (406583/1000000)⟩, ⟨135, false, (665019/1000000)⟩, ⟨134, false, (174927/250000)⟩, ⟨123, true, (341277/1000000)⟩, ⟨127, true, (47867/200000)⟩, ⟨145, true, (75073/250000)⟩, ⟨258, true, (1791/3125)⟩, ⟨234, true, (341277/1000000)⟩, ⟨78, true, (401041/1000000)⟩, ⟨45, true, (374021/1000000)⟩, ⟨35, true, (551897/1000000)⟩, ⟨34, true, (27537/62500)⟩, ⟨25, true, (413341/1000000)⟩, ⟨268, true, (10947/100000)⟩, ⟨38, true, (34231/250000)⟩, ⟨46, true, (3043/20000)⟩, ⟨27, true, (227341/1000000)⟩, ⟨67, true, (215041/1000000)⟩, ⟨256, true, (10193/31250)⟩, ⟨15, false, (113819/250000)⟩, ⟨457, true, (28573/250000)⟩, ⟨357, true, (17547/125000)⟩, ⟨47, true, (166729/1000000)⟩, ⟨37, true, (318521/1000000)⟩, ⟨236, true, (155277/1000000)⟩, ⟨149, true, (83807/500000)⟩, ⟨14, true, (169609/1000000)⟩, ⟨13, true, (6239/50000)⟩, ⟨59, true, (31111/200000)⟩, ⟨235, true, (420259/1000000)⟩, ⟨15, true, (124661/1000000)⟩, ⟨345, true, (334981/1000000)⟩, ⟨125, true, (105973/250000)⟩, ⟨456, true, (148981/1000000)⟩, ⟨256, false, (483141/1000000)⟩, ⟨26, false, (17683/40000)⟩, ⟨569, false, (12399/25000)⟩, ⟨278, false, (661531/1000000)⟩, ⟨37, false, (574521/1000000)⟩, ⟨136, true, (211769/1000000)⟩, ⟨27, false, (28771/62500)⟩, ⟨145, false, (229719/500000)⟩, ⟨358, false, (235136454677/500000000000)⟩, ⟨345, false, (235050171137/500000000000)⟩, ⟨258, false, (409963123771/500000000000)⟩, ⟨125, false, (77274532413/100000000000)⟩, ⟨248, false, (30257709957/50000000000)⟩, ⟨124, false, (5388052157/6250000000)⟩, ⟨58, false, (433699/500000)⟩, ⟨45, false, (8139260647/12500000000)⟩, ⟨38, false, (506191708037/1000000000000)⟩, ⟨35, false, (412723/500000)⟩, ⟨29, false, (5290267697/12500000000)⟩, ⟨28, false, (107805180211/200000000000)⟩, ⟨25, false, (25853438229/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (264949828863/500000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (270281/500000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (270281/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 33, 35, 39, 41, 45, 52, 53, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [55, 69, 76, 17, 75, 7], ⟨578, true, (182323/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,6, true⟩, [53, 23, 77, 25, 37, 26, 36], ⟨267, false, (40423/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [54, 24, 78, 26, 53, 45], ⟨378, false, (435301/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [53, 24, 79, 26, 77, 29, 62], ⟨179, true, (12957/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [53, 3, 13, 80, 53], ⟨78, false, (23683/40000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,2, true⟩, [0, 62, 78, 23, 46, 59], ⟨26, false, (441999/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, false⟩, [1, 63, 79, 24, 19, 75, 51], ⟨256, false, (241407/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [2, 64, 80, 25, 82, 6], ⟨568, true, (8603/62500)⟩⟩]
def state53 : List Endpoint := [⟨568, true, (8603/62500)⟩, ⟨256, false, (241407/500000)⟩, ⟨26, false, (441999/1000000)⟩, ⟨78, false, (23683/40000)⟩, ⟨179, true, (12957/125000)⟩, ⟨378, false, (435301/1000000)⟩, ⟨267, false, (40423/100000)⟩, ⟨578, true, (182323/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [55, 69, 22, 78, 21, 18, 83], ⟨56, true, (214619/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [56, 70, 23, 79, 78, 30, 8], ⟨567, true, (55289/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [56, 70, 15, 79, 18, 42, 78], ⟨347, true, (2253/6250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [55, 45, 76, 78, 23, 22], ⟨36, true, (24543/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [56, 46, 77, 79, 40, 39, 43], ⟨16, true, (13359/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [57, 47, 78, 80, 17, 84, 46], ⟨126, true, (79409/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 4,1, true⟩, [58, 48, 79, 81, 17, 20], ⟨146, false, (72691/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [59, 49, 80, 82, 17, 57], ⟨156, false, (492789/1000000)⟩⟩]
def state54 : List Endpoint := [⟨156, false, (492789/1000000)⟩, ⟨146, false, (72691/200000)⟩, ⟨126, true, (79409/200000)⟩, ⟨16, true, (13359/100000)⟩, ⟨36, true, (24543/125000)⟩, ⟨347, true, (2253/6250)⟩, ⟨567, true, (55289/500000)⟩, ⟨56, true, (214619/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [13, 73, 80, 16, 48, 37, 79], ⟨456, true, (149247/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [59, 77, 79, 38, 25, 47, 21], ⟨237, true, (22329/62500)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [55, 74, 76, 8, 49, 5, 92], ⟨17, true, (26637/250000)⟩⟩, ⟨.polynomial 41, [7, 35, 86], ⟨34, true, (220747/500000)⟩⟩, ⟨.polynomial 43, [89, 25, 80], ⟨125, true, (85067/200000)⟩⟩, ⟨.polynomial 63, [40, 35, 13], ⟨258, true, (286647/500000)⟩⟩, ⟨.polynomial 44, [89, 87, 5], ⟨345, true, (335247/1000000)⟩⟩, ⟨.polynomial 73, [23, 87, 80], ⟨378, true, (302701/1000000)⟩⟩]
def state55 : List Endpoint := [⟨378, true, (302701/1000000)⟩, ⟨345, true, (335247/1000000)⟩, ⟨258, true, (286647/500000)⟩, ⟨125, true, (85067/200000)⟩, ⟨34, true, (220747/500000)⟩, ⟨17, true, (26637/250000)⟩, ⟨237, true, (22329/62500)⟩, ⟨456, true, (149247/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 65, [14, 82, 80], ⟨569, true, (148289/500000)⟩⟩, ⟨.polynomial 3, [103, 100, 38, 40, 77], ⟨28, true, (73377/500000)⟩⟩, ⟨.polynomial 46, [39, 100, 103, 55, 79], ⟨15, true, (12501/100000)⟩⟩, ⟨.polynomial 7, [7, 92, 38, 94, 71], ⟨36, true, (98261/500000)⟩⟩, ⟨.polynomial 47, [36, 94, 32, 5, 31], ⟨235, true, (26373/62500)⟩⟩, ⟨.polynomial 13, [105, 7, 104, 98, 84], ⟨578, true, (45587/250000)⟩⟩, ⟨.polynomial 66, [3, 5, 21, 89, 14], ⟨59, true, (78121/500000)⟩⟩, ⟨.polynomial 67, [108, 99, 58, 35, 79], ⟨13, true, (62729/500000)⟩⟩]
def state56 : List Endpoint := [⟨13, true, (62729/500000)⟩, ⟨59, true, (78121/500000)⟩, ⟨578, true, (45587/250000)⟩, ⟨235, true, (26373/62500)⟩, ⟨36, true, (98261/500000)⟩, ⟨15, true, (12501/100000)⟩, ⟨28, true, (73377/500000)⟩, ⟨569, true, (148289/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨13, true, (62729/500000)⟩, ⟨59, true, (78121/500000)⟩, ⟨578, true, (45587/250000)⟩, ⟨235, true, (26373/62500)⟩, ⟨36, true, (98261/500000)⟩, ⟨15, true, (12501/100000)⟩, ⟨28, true, (73377/500000)⟩, ⟨378, true, (302701/1000000)⟩, ⟨345, true, (335247/1000000)⟩, ⟨125, true, (85067/200000)⟩, ⟨17, true, (26637/250000)⟩, ⟨237, true, (22329/62500)⟩, ⟨456, true, (149247/1000000)⟩, ⟨146, false, (72691/200000)⟩, ⟨126, true, (79409/200000)⟩, ⟨347, true, (2253/6250)⟩, ⟨56, true, (214619/500000)⟩, ⟨256, false, (241407/500000)⟩, ⟨26, false, (441999/1000000)⟩, ⟨78, false, (23683/40000)⟩, ⟨179, true, (12957/125000)⟩, ⟨267, false, (40423/100000)⟩, ⟨137, false, (406583/1000000)⟩, ⟨134, false, (174927/250000)⟩, ⟨145, true, (75073/250000)⟩, ⟨78, true, (401041/1000000)⟩, ⟨35, true, (551897/1000000)⟩, ⟨25, true, (413341/1000000)⟩, ⟨27, true, (227341/1000000)⟩, ⟨256, true, (10193/31250)⟩, ⟨15, false, (113819/250000)⟩, ⟨569, false, (12399/25000)⟩, ⟨278, false, (661531/1000000)⟩, ⟨37, false, (574521/1000000)⟩, ⟨136, true, (211769/1000000)⟩, ⟨27, false, (28771/62500)⟩, ⟨145, false, (229719/500000)⟩, ⟨358, false, (235136454677/500000000000)⟩, ⟨345, false, (235050171137/500000000000)⟩, ⟨258, false, (409963123771/500000000000)⟩, ⟨125, false, (77274532413/100000000000)⟩, ⟨248, false, (30257709957/50000000000)⟩, ⟨124, false, (5388052157/6250000000)⟩, ⟨58, false, (433699/500000)⟩, ⟨45, false, (8139260647/12500000000)⟩, ⟨38, false, (506191708037/1000000000000)⟩, ⟨35, false, (412723/500000)⟩, ⟨29, false, (5290267697/12500000000)⟩, ⟨28, false, (107805180211/200000000000)⟩, ⟨25, false, (25853438229/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (264949828863/500000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (270281/500000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (270281/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 13, 14, 15, 17, 18, 21, 23, 25, 26, 27, 28, 30, 33, 35, 38, 41, 43, 45, 49, 51, 52, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 68, [0, 56, 10, 62, 22], ⟨14, true, (85177/500000)⟩⟩, ⟨.polynomial 74, [1, 54, 69, 61, 31], ⟨139, true, (133871/1000000)⟩⟩, ⟨.polynomial 51, [64, 22, 0, 58, 24], ⟨149, true, (84217/500000)⟩⟩, ⟨.polynomial 52, [67, 37, 17, 64, 16], ⟨236, true, (155781/1000000)⟩⟩, ⟨.polynomial 75, [32, 11, 29, 15, 36], ⟨37, true, (32061/100000)⟩⟩, ⟨.polynomial 76, [0, 61, 15, 20, 27], ⟨47, true, (167801/1000000)⟩⟩, ⟨.polynomial 79, [17, 8, 69, 13, 38], ⟨357, true, (17629/125000)⟩⟩, ⟨.polynomial 70, [22, 61, 0, 63, 29], ⟨457, true, (114713/1000000)⟩⟩]
def state57 : List Endpoint := [⟨457, true, (114713/1000000)⟩, ⟨357, true, (17629/125000)⟩, ⟨47, true, (167801/1000000)⟩, ⟨37, true, (32061/100000)⟩, ⟨236, true, (155781/1000000)⟩, ⟨149, true, (84217/500000)⟩, ⟨139, true, (133871/1000000)⟩, ⟨14, true, (85177/500000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 20, [77, 59, 75, 10, 27], ⟨568, true, (34413/250000)⟩⟩, ⟨.polynomial 71, [31, 53, 71, 79, 65, 35, 24], ⟨15, false, (18103/40000)⟩⟩, ⟨.polynomial 82, [61, 37, 35, 39, 77, 73, 49], ⟨67, true, (21697/100000)⟩⟩, ⟨.polynomial 53, [19, 25, 35, 7, 71, 75, 34], ⟨256, true, (2047/6250)⟩⟩, ⟨.polynomial 23, [39, 68, 75, 11, 82, 77, 48], ⟨27, true, (227573/1000000)⟩⟩, ⟨.polynomial 24, [40, 68, 82, 77, 19, 25, 52], ⟨46, true, (19039/125000)⟩⟩, ⟨.polynomial 81, [86, 5, 80, 30, 20, 73, 31], ⟨38, true, (68731/500000)⟩⟩, ⟨.polynomial 72, [87, 66, 26, 82, 2, 73, 48], ⟨268, true, (27431/250000)⟩⟩]
def state58 : List Endpoint := [⟨268, true, (27431/250000)⟩, ⟨38, true, (68731/500000)⟩, ⟨46, true, (19039/125000)⟩, ⟨27, true, (227573/1000000)⟩, ⟨256, true, (2047/6250)⟩, ⟨67, true, (21697/100000)⟩, ⟨15, false, (18103/40000)⟩, ⟨568, true, (34413/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 28, [3, 86, 79], ⟨25, true, (413573/1000000)⟩⟩, ⟨.polynomial 29, [21, 3, 78], ⟨34, true, (220917/500000)⟩⟩, ⟨.polynomial 78, [13, 88, 11], ⟨35, true, (277321/500000)⟩⟩, ⟨.polynomial 30, [13, 89, 11], ⟨45, true, (187757/500000)⟩⟩, ⟨.polynomial 32, [9, 87, 71], ⟨78, true, (40297/100000)⟩⟩, ⟨.polynomial 33, [17, 85, 82], ⟨234, true, (341781/1000000)⟩⟩, ⟨.polynomial 35, [10, 6, 13], ⟨258, true, (35931/62500)⟩⟩, ⟨.polynomial 59, [15, 79, 77], ⟨145, true, (300713/1000000)⟩⟩]
def state59 : List Endpoint := [⟨145, true, (300713/1000000)⟩, ⟨258, true, (35931/62500)⟩, ⟨234, true, (341781/1000000)⟩, ⟨78, true, (40297/100000)⟩, ⟨45, true, (187757/500000)⟩, ⟨35, true, (277321/500000)⟩, ⟨34, true, (220917/500000)⟩, ⟨25, true, (413573/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 61, [38, 45], ⟨127, true, (48031/200000)⟩⟩, ⟨.polynomial 37, [3], ⟨123, true, (341781/1000000)⟩⟩, ⟨.polynomial 39, [2], ⟨134, false, (699287/1000000)⟩⟩, ⟨.polynomial 40, [35], ⟨135, false, (664753/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [77, 91, 98, 15, 28, 2, 0], ⟨137, false, (406223/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [78, 92, 99, 16, 33, 25, 88], ⟨367, true, (116929/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [79, 93, 100, 17, 99, 7], ⟨578, true, (91289/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,6, true⟩, [77, 24, 101, 26, 49, 27, 48], ⟨267, false, (403893/1000000)⟩⟩]
def state60 : List Endpoint := [⟨267, false, (403893/1000000)⟩, ⟨578, true, (91289/500000)⟩, ⟨367, true, (116929/1000000)⟩, ⟨137, false, (406223/1000000)⟩, ⟨135, false, (664753/1000000)⟩, ⟨134, false, (699287/1000000)⟩, ⟨123, true, (341781/1000000)⟩, ⟨127, true, (48031/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [78, 25, 102, 27, 77, 69], ⟨378, false, (43521/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [77, 25, 103, 27, 101, 30, 86], ⟨179, true, (103773/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [77, 3, 13, 104, 77], ⟨78, false, (29591/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,2, true⟩, [0, 86, 102, 24, 70, 83], ⟨26, false, (441957/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, false⟩, [1, 87, 103, 25, 19, 99, 75], ⟨256, false, (60329/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [2, 88, 104, 26, 106, 6], ⟨568, true, (137747/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [79, 93, 22, 102, 21, 18, 107], ⟨56, true, (430307/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [80, 94, 23, 103, 102, 31, 8], ⟨567, true, (110703/1000000)⟩⟩]
def state61 : List Endpoint := [⟨567, true, (110703/1000000)⟩, ⟨56, true, (430307/1000000)⟩, ⟨568, true, (137747/1000000)⟩, ⟨256, false, (60329/125000)⟩, ⟨26, false, (441957/1000000)⟩, ⟨78, false, (29591/50000)⟩, ⟨179, true, (103773/1000000)⟩, ⟨378, false, (43521/100000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨567, true, (110703/1000000)⟩, ⟨56, true, (430307/1000000)⟩, ⟨568, true, (137747/1000000)⟩, ⟨256, false, (60329/125000)⟩, ⟨26, false, (441957/1000000)⟩, ⟨78, false, (29591/50000)⟩, ⟨179, true, (103773/1000000)⟩, ⟨378, false, (43521/100000)⟩, ⟨267, false, (403893/1000000)⟩, ⟨367, true, (116929/1000000)⟩, ⟨137, false, (406223/1000000)⟩, ⟨134, false, (699287/1000000)⟩, ⟨123, true, (341781/1000000)⟩, ⟨127, true, (48031/200000)⟩, ⟨145, true, (300713/1000000)⟩, ⟨234, true, (341781/1000000)⟩, ⟨78, true, (40297/100000)⟩, ⟨35, true, (277321/500000)⟩, ⟨34, true, (220917/500000)⟩, ⟨25, true, (413573/1000000)⟩, ⟨268, true, (27431/250000)⟩, ⟨38, true, (68731/500000)⟩, ⟨46, true, (19039/125000)⟩, ⟨27, true, (227573/1000000)⟩, ⟨256, true, (2047/6250)⟩, ⟨15, false, (18103/40000)⟩, ⟨457, true, (114713/1000000)⟩, ⟨14, true, (85177/500000)⟩, ⟨13, true, (62729/500000)⟩, ⟨59, true, (78121/500000)⟩, ⟨235, true, (26373/62500)⟩, ⟨15, true, (12501/100000)⟩, ⟨345, true, (335247/1000000)⟩, ⟨125, true, (85067/200000)⟩, ⟨456, true, (149247/1000000)⟩, ⟨569, false, (12399/25000)⟩, ⟨278, false, (661531/1000000)⟩, ⟨37, false, (574521/1000000)⟩, ⟨136, true, (211769/1000000)⟩, ⟨145, false, (229719/500000)⟩, ⟨358, false, (235136454677/500000000000)⟩, ⟨345, false, (235050171137/500000000000)⟩, ⟨258, false, (409963123771/500000000000)⟩, ⟨125, false, (77274532413/100000000000)⟩, ⟨248, false, (30257709957/50000000000)⟩, ⟨124, false, (5388052157/6250000000)⟩, ⟨58, false, (433699/500000)⟩, ⟨45, false, (8139260647/12500000000)⟩, ⟨38, false, (506191708037/1000000000000)⟩, ⟨35, false, (412723/500000)⟩, ⟨29, false, (5290267697/12500000000)⟩, ⟨25, false, (25853438229/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (264949828863/500000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (270281/500000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (270281/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 39, 40, 41, 43, 45, 48, 49, 52, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [43, 56, 13, 65, 15, 32, 64], ⟨347, true, (360743/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [42, 35, 62, 64, 19, 18], ⟨36, true, (49283/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [43, 36, 63, 65, 30, 29, 33], ⟨16, true, (67061/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [44, 37, 64, 66, 15, 70, 36], ⟨126, true, (79527/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 4,1, true⟩, [45, 38, 65, 67, 15, 18], ⟨146, false, (363117/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [12, 58, 65, 14, 37, 31, 64], ⟨456, true, (29881/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [45, 62, 64, 32, 21, 36, 18], ⟨237, true, (89503/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [42, 59, 61, 7, 38, 4, 77], ⟨17, true, (106713/1000000)⟩⟩]
def state62 : List Endpoint := [⟨17, true, (106713/1000000)⟩, ⟨237, true, (89503/250000)⟩, ⟨456, true, (29881/200000)⟩, ⟨146, false, (363117/1000000)⟩, ⟨126, true, (79527/200000)⟩, ⟨16, true, (67061/500000)⟩, ⟨36, true, (49283/250000)⟩, ⟨347, true, (360743/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 41, [6, 30, 71], ⟨34, true, (110611/250000)⟩⟩, ⟨.polynomial 43, [74, 22, 65], ⟨125, true, (85231/200000)⟩⟩, ⟨.polynomial 63, [34, 30, 12], ⟨258, true, (574991/1000000)⟩⟩, ⟨.polynomial 44, [74, 72, 5], ⟨345, true, (67081/200000)⟩⟩, ⟨.polynomial 73, [21, 72, 65], ⟨378, true, (302929/1000000)⟩⟩, ⟨.polynomial 3, [87, 84, 32, 34, 62], ⟨28, true, (147063/1000000)⟩⟩, ⟨.polynomial 46, [33, 84, 87, 43, 64], ⟨15, true, (31303/250000)⟩⟩, ⟨.polynomial 7, [6, 76, 32, 78, 56], ⟨36, true, (197253/1000000)⟩⟩]
def state63 : List Endpoint := [⟨36, true, (197253/1000000)⟩, ⟨15, true, (31303/250000)⟩, ⟨28, true, (147063/1000000)⟩, ⟨378, true, (302929/1000000)⟩, ⟨345, true, (67081/200000)⟩, ⟨258, true, (574991/1000000)⟩, ⟨125, true, (85231/200000)⟩, ⟨34, true, (110611/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 47, [31, 78, 28, 4, 27], ⟨235, true, (422923/1000000)⟩⟩, ⟨.polynomial 13, [89, 6, 88, 82, 68], ⟨578, true, (2853/15625)⟩⟩, ⟨.polynomial 67, [91, 82, 45, 30, 63], ⟨13, true, (31463/250000)⟩⟩, ⟨.polynomial 68, [0, 77, 11, 83, 29], ⟨14, true, (34163/200000)⟩⟩, ⟨.polynomial 74, [1, 75, 90, 82, 45], ⟨139, true, (539/4000)⟩⟩, ⟨.polynomial 51, [85, 27, 0, 79, 31], ⟨149, true, (8447/50000)⟩⟩, ⟨.polynomial 52, [88, 60, 18, 85, 17], ⟨236, true, (156077/1000000)⟩⟩, ⟨.polynomial 75, [46, 10, 39, 16, 59], ⟨37, true, (80573/250000)⟩⟩]
def state64 : List Endpoint := [⟨37, true, (80573/250000)⟩, ⟨236, true, (156077/1000000)⟩, ⟨149, true, (8447/50000)⟩, ⟨139, true, (539/4000)⟩, ⟨14, true, (34163/200000)⟩, ⟨13, true, (31463/250000)⟩, ⟨578, true, (2853/15625)⟩, ⟨235, true, (422923/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 76, [0, 82, 16, 23, 34], ⟨47, true, (3371/20000)⟩⟩, ⟨.polynomial 79, [18, 7, 90, 12, 61], ⟨357, true, (141403/1000000)⟩⟩, ⟨.polynomial 70, [25, 82, 0, 84, 36], ⟨457, true, (1437/12500)⟩⟩, ⟨.polynomial 20, [98, 80, 96, 9, 32], ⟨568, true, (137749/1000000)⟩⟩, ⟨.polynomial 71, [38, 75, 92, 100, 86, 45, 27], ⟨15, false, (56361/125000)⟩⟩, ⟨.polynomial 82, [82, 48, 45, 53, 98, 94, 71], ⟨67, true, (27303/125000)⟩⟩, ⟨.polynomial 53, [18, 26, 44, 7, 92, 96, 41], ⟨256, true, (328311/1000000)⟩⟩, ⟨.polynomial 23, [50, 89, 96, 11, 103, 98, 70], ⟨27, true, (227713/1000000)⟩⟩]
def state65 : List Endpoint := [⟨27, true, (227713/1000000)⟩, ⟨256, true, (328311/1000000)⟩, ⟨67, true, (27303/125000)⟩, ⟨15, false, (56361/125000)⟩, ⟨568, true, (137749/1000000)⟩, ⟨457, true, (1437/12500)⟩, ⟨357, true, (141403/1000000)⟩, ⟨47, true, (3371/20000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨27, true, (227713/1000000)⟩, ⟨256, true, (328311/1000000)⟩, ⟨67, true, (27303/125000)⟩, ⟨15, false, (56361/125000)⟩, ⟨568, true, (137749/1000000)⟩, ⟨457, true, (1437/12500)⟩, ⟨357, true, (141403/1000000)⟩, ⟨47, true, (3371/20000)⟩, ⟨37, true, (80573/250000)⟩, ⟨236, true, (156077/1000000)⟩, ⟨149, true, (8447/50000)⟩, ⟨14, true, (34163/200000)⟩, ⟨13, true, (31463/250000)⟩, ⟨235, true, (422923/1000000)⟩, ⟨36, true, (197253/1000000)⟩, ⟨15, true, (31303/250000)⟩, ⟨28, true, (147063/1000000)⟩, ⟨345, true, (67081/200000)⟩, ⟨125, true, (85231/200000)⟩, ⟨237, true, (89503/250000)⟩, ⟨456, true, (29881/200000)⟩, ⟨126, true, (79527/200000)⟩, ⟨56, true, (430307/1000000)⟩, ⟨256, false, (60329/125000)⟩, ⟨26, false, (441957/1000000)⟩, ⟨267, false, (403893/1000000)⟩, ⟨569, false, (12399/25000)⟩, ⟨278, false, (661531/1000000)⟩, ⟨37, false, (574521/1000000)⟩, ⟨136, true, (211769/1000000)⟩, ⟨145, false, (229719/500000)⟩, ⟨358, false, (235136454677/500000000000)⟩, ⟨345, false, (235050171137/500000000000)⟩, ⟨258, false, (409963123771/500000000000)⟩, ⟨125, false, (77274532413/100000000000)⟩, ⟨248, false, (30257709957/50000000000)⟩, ⟨124, false, (5388052157/6250000000)⟩, ⟨58, false, (433699/500000)⟩, ⟨45, false, (8139260647/12500000000)⟩, ⟨38, false, (506191708037/1000000000000)⟩, ⟨35, false, (412723/500000)⟩, ⟨25, false, (25853438229/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (264949828863/500000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (270281/500000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (270281/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 20, 22, 25, 26, 28, 33, 35, 36, 40, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 81, [64, 4, 58, 22, 16, 51, 23], ⟨38, true, (68899/500000)⟩⟩, ⟨.polynomial 72, [65, 44, 20, 60, 1, 51, 29], ⟨268, true, (109867/1000000)⟩⟩, ⟨.polynomial 28, [2, 64, 57], ⟨25, true, (413713/1000000)⟩⟩, ⟨.polynomial 32, [5, 62, 46], ⟨78, true, (50553/125000)⟩⟩, ⟨.polynomial 33, [13, 60, 57], ⟨234, true, (342077/1000000)⟩⟩, ⟨.polynomial 35, [6, 3, 9], ⟨258, true, (575927/1000000)⟩⟩, ⟨.polynomial 59, [11, 54, 52], ⟨145, true, (1881/6250)⟩⟩, ⟨.polynomial 61, [28, 32], ⟨127, true, (240643/1000000)⟩⟩]
def state66 : List Endpoint := [⟨127, true, (240643/1000000)⟩, ⟨145, true, (1881/6250)⟩, ⟨258, true, (575927/1000000)⟩, ⟨234, true, (342077/1000000)⟩, ⟨78, true, (50553/125000)⟩, ⟨25, true, (413713/1000000)⟩, ⟨268, true, (109867/1000000)⟩, ⟨38, true, (68899/500000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 37, [3], ⟨123, true, (342077/1000000)⟩⟩, ⟨.polynomial 39, [2], ⟨134, false, (4369/6250)⟩⟩, ⟨.polynomial 40, [27], ⟨135, false, (132919/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [52, 66, 73, 11, 23, 2, 0], ⟨137, false, (101503/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [53, 67, 74, 12, 26, 21, 63], ⟨367, true, (29269/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [54, 68, 75, 13, 74, 7], ⟨578, true, (182727/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,6, true⟩, [54, 20, 76, 22, 38, 23, 37], ⟨267, false, (50463/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [55, 21, 77, 23, 54, 46], ⟨378, false, (435137/1000000)⟩⟩]
def state67 : List Endpoint := [⟨378, false, (435137/1000000)⟩, ⟨267, false, (50463/125000)⟩, ⟨578, true, (182727/1000000)⟩, ⟨367, true, (29269/250000)⟩, ⟨137, false, (101503/250000)⟩, ⟨135, false, (132919/200000)⟩, ⟨134, false, (4369/6250)⟩, ⟨123, true, (342077/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [54, 21, 78, 23, 76, 26, 61], ⟨179, true, (51923/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [54, 3, 13, 79, 54], ⟨78, false, (591671/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [0, 61, 77, 20, 79, 4], ⟨568, true, (27561/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [54, 66, 17, 75, 74, 24, 5], ⟨567, true, (13847/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [54, 66, 12, 75, 15, 37, 74], ⟨347, true, (180449/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [53, 41, 72, 74, 33, 32, 36], ⟨16, true, (134437/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [54, 42, 73, 75, 13, 79, 40], ⟨126, true, (49747/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 4,1, true⟩, [55, 43, 74, 76, 13, 16], ⟨146, false, (362919/1000000)⟩⟩]
def state68 : List Endpoint := [⟨146, false, (362919/1000000)⟩, ⟨126, true, (49747/125000)⟩, ⟨16, true, (134437/1000000)⟩, ⟨347, true, (180449/500000)⟩, ⟨567, true, (13847/125000)⟩, ⟨568, true, (27561/200000)⟩, ⟨78, false, (591671/1000000)⟩, ⟨179, true, (51923/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [56, 44, 75, 77, 13, 54], ⟨156, false, (123133/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [9, 68, 75, 12, 42, 30, 74], ⟨456, true, (149501/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [56, 72, 74, 31, 21, 39, 17], ⟨237, true, (358441/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [53, 69, 71, 7, 42, 5, 87], ⟨17, true, (10681/100000)⟩⟩, ⟨.polynomial 83, [25, 66], ⟨24, true, (268067/1000000)⟩⟩, ⟨.polynomial 43, [84, 21, 75], ⟨125, true, (426643/1000000)⟩⟩, ⟨.polynomial 63, [31, 28, 11], ⟨258, true, (575983/1000000)⟩⟩, ⟨.polynomial 44, [84, 82, 5], ⟨345, true, (335501/1000000)⟩⟩]
def state69 : List Endpoint := [⟨345, true, (335501/1000000)⟩, ⟨258, true, (575983/1000000)⟩, ⟨125, true, (426643/1000000)⟩, ⟨24, true, (268067/1000000)⟩, ⟨17, true, (10681/100000)⟩, ⟨237, true, (358441/1000000)⟩, ⟨456, true, (149501/1000000)⟩, ⟨156, false, (123133/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨345, true, (335501/1000000)⟩, ⟨258, true, (575983/1000000)⟩, ⟨125, true, (426643/1000000)⟩, ⟨24, true, (268067/1000000)⟩, ⟨17, true, (10681/100000)⟩, ⟨237, true, (358441/1000000)⟩, ⟨456, true, (149501/1000000)⟩, ⟨156, false, (123133/250000)⟩, ⟨146, false, (362919/1000000)⟩, ⟨126, true, (49747/125000)⟩, ⟨347, true, (180449/500000)⟩, ⟨567, true, (13847/125000)⟩, ⟨78, false, (591671/1000000)⟩, ⟨179, true, (51923/500000)⟩, ⟨267, false, (50463/125000)⟩, ⟨367, true, (29269/250000)⟩, ⟨137, false, (101503/250000)⟩, ⟨134, false, (4369/6250)⟩, ⟨123, true, (342077/1000000)⟩, ⟨145, true, (1881/6250)⟩, ⟨234, true, (342077/1000000)⟩, ⟨25, true, (413713/1000000)⟩, ⟨38, true, (68899/500000)⟩, ⟨15, false, (56361/125000)⟩, ⟨14, true, (34163/200000)⟩, ⟨278, false, (661531/1000000)⟩, ⟨37, false, (574521/1000000)⟩, ⟨136, true, (211769/1000000)⟩, ⟨145, false, (229719/500000)⟩, ⟨345, false, (235050171137/500000000000)⟩, ⟨258, false, (409963123771/500000000000)⟩, ⟨125, false, (77274532413/100000000000)⟩, ⟨124, false, (5388052157/6250000000)⟩, ⟨35, false, (412723/500000)⟩, ⟨25, false, (25853438229/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (264949828863/500000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (270281/500000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (270281/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 17, 19, 20, 22, 23, 25, 27, 29, 31, 35, 43, 59, 60, 61, 62, 64, 65, 66, 68, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 73, [15, 42, 36], ⟨378, true, (75769/250000)⟩⟩, ⟨.polynomial 65, [12, 38, 36], ⟨569, true, (37097/125000)⟩⟩, ⟨.polynomial 3, [58, 55, 23, 24, 35], ⟨28, true, (73627/500000)⟩⟩, ⟨.polynomial 47, [23, 47, 21, 3, 20], ⟨235, true, (211743/500000)⟩⟩, ⟨.polynomial 13, [58, 5, 57, 51, 38], ⟨578, true, (36547/200000)⟩⟩, ⟨.polynomial 67, [60, 51, 29, 23, 37], ⟨13, true, (126093/1000000)⟩⟩, ⟨.polynomial 68, [0, 47, 10, 52, 22], ⟨14, true, (10693/62500)⟩⟩, ⟨.polynomial 74, [1, 45, 59, 51, 30], ⟨139, true, (16913/125000)⟩⟩]
def state70 : List Endpoint := [⟨139, true, (16913/125000)⟩, ⟨14, true, (10693/62500)⟩, ⟨13, true, (126093/1000000)⟩, ⟨578, true, (36547/200000)⟩, ⟨235, true, (211743/500000)⟩, ⟨28, true, (73627/500000)⟩, ⟨569, true, (37097/125000)⟩, ⟨378, true, (75769/250000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 51, [54, 21, 0, 49, 24], ⟨149, true, (42313/250000)⟩⟩, ⟨.polynomial 52, [57, 36, 18, 54, 17], ⟨236, true, (5/32)⟩⟩, ⟨.polynomial 79, [15, 5, 57, 9, 35], ⟨357, true, (141619/1000000)⟩⟩, ⟨.polynomial 70, [21, 50, 0, 52, 27], ⟨457, true, (23021/200000)⟩⟩, ⟨.polynomial 20, [65, 48, 63, 7, 24], ⟨568, true, (68903/500000)⟩⟩, ⟨.polynomial 53, [13, 22, 32, 3, 57, 61, 30], ⟨256, true, (13151/40000)⟩⟩, ⟨.polynomial 23, [35, 55, 61, 7, 68, 63, 42], ⟨27, true, (227797/1000000)⟩⟩, ⟨.polynomial 24, [36, 55, 68, 63, 12, 21, 45], ⟨46, true, (152491/1000000)⟩⟩]
def state71 : List Endpoint := [⟨46, true, (152491/1000000)⟩, ⟨27, true, (227797/1000000)⟩, ⟨256, true, (13151/40000)⟩, ⟨568, true, (68903/500000)⟩, ⟨457, true, (23021/200000)⟩, ⟨357, true, (141619/1000000)⟩, ⟨236, true, (5/32)⟩, ⟨149, true, (42313/250000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 72, [72, 52, 21, 67, 1, 58, 42], ⟨268, true, (2199/20000)⟩⟩, ⟨.polynomial 57, [19, 52, 26, 54, 3, 30, 24], ⟨279, true, (3516/15625)⟩⟩, ⟨.polynomial 84, [62, 53, 45, 55, 61, 31, 25], ⟨379, true, (3193/20000)⟩⟩, ⟨.polynomial 28, [4, 73, 66], ⟨25, true, (413797/1000000)⟩⟩, ⟨.polynomial 31, [4, 71, 60], ⟨48, true, (338491/1000000)⟩⟩, ⟨.polynomial 33, [11, 69, 66], ⟨234, true, (1369/4000)⟩⟩, ⟨.polynomial 85, [70, 5, 62], ⟨248, true, (5919/20000)⟩⟩, ⟨.polynomial 58, [70, 5, 60], ⟨259, true, (25689/62500)⟩⟩]
def state72 : List Endpoint := [⟨259, true, (25689/62500)⟩, ⟨248, true, (5919/20000)⟩, ⟨234, true, (1369/4000)⟩, ⟨48, true, (338491/1000000)⟩, ⟨25, true, (413797/1000000)⟩, ⟨379, true, (3193/20000)⟩, ⟨279, true, (3516/15625)⟩, ⟨268, true, (2199/20000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨259, true, (25689/62500)⟩, ⟨248, true, (5919/20000)⟩, ⟨234, true, (1369/4000)⟩, ⟨48, true, (338491/1000000)⟩, ⟨25, true, (413797/1000000)⟩, ⟨379, true, (3193/20000)⟩, ⟨279, true, (3516/15625)⟩, ⟨568, true, (68903/500000)⟩, ⟨457, true, (23021/200000)⟩, ⟨357, true, (141619/1000000)⟩, ⟨236, true, (5/32)⟩, ⟨149, true, (42313/250000)⟩, ⟨235, true, (211743/500000)⟩, ⟨569, true, (37097/125000)⟩, ⟨345, true, (335501/1000000)⟩, ⟨24, true, (268067/1000000)⟩, ⟨456, true, (149501/1000000)⟩, ⟨126, true, (49747/125000)⟩, ⟨267, false, (50463/125000)⟩, ⟨145, false, (229719/500000)⟩, ⟨345, false, (235050171137/500000000000)⟩, ⟨125, false, (77274532413/100000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (270281/500000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 20, 22, 24, 27, 30, 33, 38, 52, 53, 55, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 74, 76, 77, 78, 79, 80] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 86, [29, 28, 7], ⟨358, true, (161903/500000)⟩⟩, ⟨.polynomial 87, [10, 6, 24], ⟨359, true, (394269/1000000)⟩⟩, ⟨.polynomial 59, [10, 29, 27], ⟨145, true, (60221/200000)⟩⟩, ⟨.polynomial 61, [20, 21], ⟨127, true, (240923/1000000)⟩⟩, ⟨.polynomial 37, [6], ⟨123, true, (1369/4000)⟩⟩, ⟨.polynomial 39, [2], ⟨134, false, (139779/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [27, 31, 2, 38, 8, 20, 37], ⟨347, true, (11281/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [27, 23, 36, 37, 46, 22, 11], ⟨26, true, (23887/125000)⟩⟩]
def state73 : List Endpoint := [⟨26, true, (23887/125000)⟩, ⟨347, true, (11281/31250)⟩, ⟨134, false, (139779/200000)⟩, ⟨123, true, (1369/4000)⟩, ⟨127, true, (240923/1000000)⟩, ⟨145, true, (60221/200000)⟩, ⟨359, true, (394269/1000000)⟩, ⟨358, true, (161903/500000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 4,1, true⟩, [28, 24, 37, 38, 2, 5], ⟨146, false, (362803/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [28, 34, 36, 17, 11, 21, 4], ⟨237, true, (358693/1000000)⟩⟩]
def state74 : List Endpoint := [⟨237, true, (358693/1000000)⟩, ⟨146, false, (362803/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-1369/4000),[])]
def factor6 : Polynomial := [(1,[2]), (-1,[1]), ((-211743/500000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-25689/62500),[])]
def factor8 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-161903/500000),[])]
def factor9 : Polynomial := [((664499/1000000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor10 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-394269/1000000),[])]
def factor11 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-42313/250000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-5/32),[])]
def factor14 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-37097/125000),[])]
def factor16 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-358693/1000000),[])]
def factor18 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-11281/31250),[])]
def factor20 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-3516/15625),[])]
def factor24 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]),(-1,[3])]
def factor29 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation30
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation30
def factor30 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (3,4,5,9) [6, 7] false
end CoordinateRelation31
def factor31 : Polynomial := [((32/125),[]), (-1,[3, 4]), (1,[2, 3]), (1,[4, 13]), (-1,[2, 13]), (-1,[12])]
namespace CoordinateRelation32
def rel : Relation := Relation.quad (4,5,9,6) [7] false
end CoordinateRelation32
def factor32 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (-1,[6, 13]), (1,[3, 6]), (1,[7, 12]), (-1,[7])]
namespace CoordinateRelation33
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation33
def factor33 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
namespace CoordinateRelation34
def terms : SignedPoly := earSupportTerms (1,0,2,6,4) true (109599961/100000000)
end CoordinateRelation34
def factor34 : Polynomial := [((-73319661/100000000),[5]), ((73319661/100000000),[0]), ((109599961/100000000),[5, 6]), ((-109599961/100000000),[0, 6])]
def factor35 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-338491/1000000),[])]
def factor36 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-5919/20000),[])]
def factor37 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor38 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-413797/1000000),[])]
def factor40 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
namespace CoordinateRelation41
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation41
def factor41 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state74, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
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
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (1369/4000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((1369/4000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (211743/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((211743/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (25689/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((25689/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (161903/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((161903/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (335501/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((335501/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (394269/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((394269/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (42313/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((42313/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (5/32)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((5/32):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (37097/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((37097/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (358693/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((358693/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (11281/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((11281/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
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
  · have he := hb (⟨279, true, (3516/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((3516/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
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
  · have hr := quad_cost_clause p.domain hs (3,4,5,9) [6, 7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (4,5,9,6) [7] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation33.terms (by simpa [CoordinateRelation33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation33.terms) hs (by decide +kernel) hr
    unfold factor33
    norm_num [CoordinateRelation33.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 1 0 2 6 4 true (3049/10000) (4371/10000) (3049/10000) (109599961/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (1,0,2) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨12, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,6) true (4371/10000) (23887/125000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨26, true, (23887/125000)⟩) (by decide +kernel)))
      (square_floor hs (2,6,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨246, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.terms) hs (by decide +kernel) hr
    have hU := hb (⟨146, false, (362803/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,6)) ≤ (((362803/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,4,1)) :=
      Bracket.read_sound (b := (0,4,1)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,4,1)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor34
    norm_num [CoordinateRelation34.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨48, true, (338491/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((338491/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (5919/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((5919/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨25, true, (413797/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((413797/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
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

def terminalBox : Box := [((22367/125000),(2983/6250)), ((7061/50000),(77041/250000)), ((151409/250000),(37833/50000)), ((70691/125000),(355831/500000)), ((69397/125000),(355831/500000)), ((70691/125000),(104651/125000)), ((672979/1000000),(811083/1000000)), ((31643/125000),(232443/500000)), ((11389/31250),(276543/500000)), ((40511/62500),(837481/1000000)), ((907907/1000000),1), ((150671/1000000),(39021/100000)), ((7061/50000),(151033/500000)), ((386501/500000),1)]

def box0 : Box := [((133069/1000000),(109867/200000)), ((63323/500000),(10049/25000)), ((54127/100000),(412723/500000)), ((270281/500000),(412723/500000)), ((265047/500000),(412723/500000)), ((270281/500000),(433699/500000)), ((58973/100000),(87303/100000)), ((202529/1000000),(76241/125000)), ((284249/1000000),(650361/1000000)), ((311547/500000),(220/251)), ((50401/62500),1), ((26617/200000),(459297/1000000)), ((63323/500000),(391891/1000000)), ((708219/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(133069/1000000)⟩, ⟨1,1,true,(63323/500000)⟩, ⟨2,11,false,(459297/1000000)⟩, ⟨3,12,true,(63323/500000)⟩, ⟨4,11,true,(26617/200000)⟩, ⟨5,1,false,(205411/500000)⟩, ⟨5,2,true,(54127/100000)⟩, ⟨6,1,false,(10049/25000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((133069/1000000),(109867/200000)), ((63323/500000),(10049/25000)), ((137533/250000),(793863/1000000)), ((270281/500000),(412723/500000)), ((53767/100000),(761703/1000000)), ((270281/500000),(853557/1000000)), ((58973/100000),(87303/100000)), ((202529/1000000),(76241/125000)), ((284249/1000000),(650361/1000000)), ((311547/500000),(220/251)), ((434107/500000),1), ((26617/200000),(459297/1000000)), ((63323/500000),(188409/500000)), ((354907/500000),1)]
def cutGroup1 : List Cut := [⟨6,2,true,(137533/250000)⟩, ⟨7,4,true,(53767/100000)⟩, ⟨8,2,false,(793863/1000000)⟩, ⟨8,10,true,(434107/500000)⟩, ⟨9,4,false,(761703/1000000)⟩, ⟨10,12,false,(188409/500000)⟩, ⟨11,13,true,(354907/500000)⟩, ⟨12,5,false,(853557/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((133069/1000000),(109867/200000)), ((63323/500000),(384627/1000000)), ((137533/250000),(793863/1000000)), ((270281/500000),(412723/500000)), ((53767/100000),(761703/1000000)), ((270281/500000),(853557/1000000)), ((58973/100000),(856953/1000000)), ((234181/1000000),(575403/1000000)), ((284249/1000000),(592673/1000000)), ((311547/500000),(853557/1000000)), ((434107/500000),1), ((26617/200000),(459297/1000000)), ((63323/500000),(188409/500000)), ((369523/500000),1)]
def cutGroup2 : List Cut := [⟨12,13,true,(369523/500000)⟩, ⟨13,7,true,(234181/1000000)⟩, ⟨14,6,false,(432839/500000)⟩, ⟨15,7,false,(575403/1000000)⟩, ⟨16,6,false,(856953/1000000)⟩, ⟨17,1,false,(384627/1000000)⟩, ⟨18,9,false,(853557/1000000)⟩, ⟨19,8,false,(592673/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((17423/125000),(109867/200000)), ((6511/50000),(384627/1000000)), ((137533/250000),(793863/1000000)), ((270281/500000),(412723/500000)), ((53767/100000),(761703/1000000)), ((270281/500000),(853557/1000000)), ((635961/1000000),(856953/1000000)), ((234181/1000000),(575403/1000000)), ((35167/100000),(592673/1000000)), ((316781/500000),(853557/1000000)), ((434107/500000),1), ((17423/125000),(459297/1000000)), ((6511/50000),(188409/500000)), ((369523/500000),1)]
def cutGroup3 : List Cut := [⟨20,9,true,(316781/500000)⟩, ⟨21,8,true,(306849/1000000)⟩, ⟨22,6,true,(635961/1000000)⟩, ⟨23,8,true,(35167/100000)⟩, ⟨24,0,true,(17423/125000)⟩, ⟨25,11,true,(17423/125000)⟩, ⟨26,12,true,(6511/50000)⟩, ⟨27,1,true,(6511/50000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((17423/125000),(511621/1000000)), ((6511/50000),(372811/1000000)), ((137533/250000),(793863/1000000)), ((68657/125000),(761703/1000000)), ((270281/500000),(761703/1000000)), ((68657/125000),(853557/1000000)), ((635961/1000000),(856953/1000000)), ((234181/1000000),(548941/1000000)), ((35167/100000),(592673/1000000)), ((316781/500000),(853557/1000000)), ((434107/500000),1), ((17423/125000),(459297/1000000)), ((6511/50000),(70273/200000)), ((369523/500000),1)]
def cutGroup4 : List Cut := [⟨28,3,false,(761703/1000000)⟩, ⟨28,4,true,(270281/500000)⟩, ⟨29,0,false,(511621/1000000)⟩, ⟨30,1,false,(372811/1000000)⟩, ⟨30,3,true,(68657/125000)⟩, ⟨31,12,false,(70273/200000)⟩, ⟨32,7,false,(548941/1000000)⟩, ⟨33,5,true,(68657/125000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((28027/200000),(511621/1000000)), ((130357/1000000),(344541/1000000)), ((579679/1000000),(793863/1000000)), ((68657/125000),(761703/1000000)), ((270281/500000),(761703/1000000)), ((68657/125000),(853557/1000000)), ((26759/40000),(856953/1000000)), ((234181/1000000),(548941/1000000)), ((35167/100000),(592673/1000000)), ((316781/500000),(853557/1000000)), ((434107/500000),1), ((35041/250000),(105803/250000)), ((130357/1000000),(70273/200000)), ((369523/500000),1)]
def cutGroup5 : List Cut := [⟨34,6,true,(26759/40000)⟩, ⟨0,0,true,(28027/200000)⟩, ⟨1,1,true,(130357/1000000)⟩, ⟨35,11,false,(105803/250000)⟩, ⟨3,12,true,(130357/1000000)⟩, ⟨4,11,true,(35041/250000)⟩, ⟨5,1,false,(344541/1000000)⟩, ⟨5,2,true,(579679/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((28027/200000),(511621/1000000)), ((130357/1000000),(344541/1000000)), ((579679/1000000),(96797/125000)), ((68657/125000),(761703/1000000)), ((541381/1000000),(734107/1000000)), ((68657/125000),(845963/1000000)), ((26759/40000),(856953/1000000)), ((234181/1000000),(548941/1000000)), ((35167/100000),(592673/1000000)), ((316781/500000),(853557/1000000)), ((443673/500000),1), ((35041/250000),(421391/1000000)), ((130357/1000000),(350347/1000000)), ((369523/500000),1)]
def cutGroup6 : List Cut := [⟨36,11,false,(421391/1000000)⟩, ⟨7,4,true,(541381/1000000)⟩, ⟨7,12,false,(350679/1000000)⟩, ⟨8,2,false,(96797/125000)⟩, ⟨8,10,true,(443673/500000)⟩, ⟨9,4,false,(734107/1000000)⟩, ⟨10,12,false,(350347/1000000)⟩, ⟨12,5,false,(845963/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((28027/200000),(511621/1000000)), ((130357/1000000),(344541/1000000)), ((579679/1000000),(96797/125000)), ((68657/125000),(761703/1000000)), ((541381/1000000),(734107/1000000)), ((68657/125000),(845963/1000000)), ((26759/40000),(830551/1000000)), ((242617/1000000),(532623/1000000)), ((35167/100000),(572569/1000000)), ((40141/62500),(845963/1000000)), ((443673/500000),1), ((35041/250000),(421391/1000000)), ((130357/1000000),(350347/1000000)), ((37799/50000),1)]
def cutGroup7 : List Cut := [⟨12,13,true,(37799/50000)⟩, ⟨13,7,true,(242617/1000000)⟩, ⟨14,6,false,(212593/250000)⟩, ⟨16,6,false,(830551/1000000)⟩, ⟨18,9,false,(845963/1000000)⟩, ⟨19,8,false,(572569/1000000)⟩, ⟨37,7,false,(532623/1000000)⟩, ⟨20,9,true,(40141/62500)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((28881/200000),(511621/1000000)), ((66281/500000),(344541/1000000)), ((579679/1000000),(96797/125000)), ((68657/125000),(734107/1000000)), ((68657/125000),(734107/1000000)), ((68657/125000),(845963/1000000)), ((26759/40000),(830551/1000000)), ((242617/1000000),(253173/500000)), ((355381/1000000),(572569/1000000)), ((40141/62500),(845963/1000000)), ((443673/500000),1), ((28881/200000),(421391/1000000)), ((66281/500000),(350347/1000000)), ((37799/50000),1)]
def cutGroup8 : List Cut := [⟨38,7,false,(253173/500000)⟩, ⟨23,8,true,(355381/1000000)⟩, ⟨24,0,true,(28881/200000)⟩, ⟨25,11,true,(28881/200000)⟩, ⟨26,12,true,(66281/500000)⟩, ⟨27,1,true,(66281/500000)⟩, ⟨28,3,false,(734107/1000000)⟩, ⟨28,4,true,(68657/125000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((22367/125000),(246631/500000)), ((4357/31250),(343991/1000000)), ((579679/1000000),(96797/125000)), ((69397/125000),(734107/1000000)), ((68657/125000),(734107/1000000)), ((69397/125000),(845963/1000000)), ((26759/40000),(830551/1000000)), ((242617/1000000),(253173/500000)), ((355381/1000000),(572569/1000000)), ((40141/62500),(845963/1000000)), ((443673/500000),1), ((28881/200000),(421391/1000000)), ((66281/500000),(162347/500000)), ((37799/50000),1)]
def cutGroup9 : List Cut := [⟨29,0,false,(246631/500000)⟩, ⟨30,1,false,(343991/1000000)⟩, ⟨30,3,true,(69397/125000)⟩, ⟨31,12,false,(162347/500000)⟩, ⟨33,5,true,(69397/125000)⟩, ⟨0,0,true,(144901/1000000)⟩, ⟨39,0,true,(22367/125000)⟩, ⟨1,1,true,(4357/31250)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((22367/125000),(246631/500000)), ((4357/31250),(77041/250000)), ((151409/250000),(96797/125000)), ((69397/125000),(734107/1000000)), ((34403/62500),(734107/1000000)), ((69397/125000),(845963/1000000)), ((26759/40000),(830551/1000000)), ((242617/1000000),(253173/500000)), ((355381/1000000),(572569/1000000)), ((40141/62500),(845963/1000000)), ((443673/500000),1), ((146467/1000000),(39021/100000)), ((4357/31250),(323083/1000000)), ((37799/50000),1)]
def cutGroup10 : List Cut := [⟨35,11,false,(12363/31250)⟩, ⟨3,12,true,(4357/31250)⟩, ⟨4,11,true,(146467/1000000)⟩, ⟨5,1,false,(77041/250000)⟩, ⟨5,2,true,(151409/250000)⟩, ⟨36,11,false,(39021/100000)⟩, ⟨7,4,true,(34403/62500)⟩, ⟨7,12,false,(323083/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((22367/125000),(246631/500000)), ((4357/31250),(77041/250000)), ((151409/250000),(37833/50000)), ((69397/125000),(734107/1000000)), ((34403/62500),(355831/500000)), ((69397/125000),(837481/1000000)), ((26759/40000),(811083/1000000)), ((31643/125000),(253173/500000)), ((355381/1000000),(572569/1000000)), ((40141/62500),(837481/1000000)), ((907907/1000000),1), ((146467/1000000),(39021/100000)), ((4357/31250),(323083/1000000)), ((386501/500000),1)]
def cutGroup11 : List Cut := [⟨8,2,false,(37833/50000)⟩, ⟨8,10,true,(907907/1000000)⟩, ⟨9,4,false,(355831/500000)⟩, ⟨12,5,false,(837481/1000000)⟩, ⟨12,13,true,(386501/500000)⟩, ⟨13,7,true,(31643/125000)⟩, ⟨16,6,false,(811083/1000000)⟩, ⟨18,9,false,(837481/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((22367/125000),(246631/500000)), ((4357/31250),(77041/250000)), ((151409/250000),(37833/50000)), ((69397/125000),(734107/1000000)), ((34403/62500),(355831/500000)), ((69397/125000),(837481/1000000)), ((672979/1000000),(811083/1000000)), ((31643/125000),(232443/500000)), ((11389/31250),(276543/500000)), ((40511/62500),(837481/1000000)), ((907907/1000000),1), ((150671/1000000),(39021/100000)), ((7061/50000),(323083/1000000)), ((386501/500000),1)]
def cutGroup12 : List Cut := [⟨19,8,false,(56379/100000)⟩, ⟨20,9,true,(40511/62500)⟩, ⟨38,7,false,(232443/500000)⟩, ⟨40,8,false,(276543/500000)⟩, ⟨22,6,true,(672979/1000000)⟩, ⟨23,8,true,(11389/31250)⟩, ⟨25,11,true,(150671/1000000)⟩, ⟨26,12,true,(7061/50000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨27,1,true,(7061/50000)⟩, ⟨28,3,false,(355831/500000)⟩, ⟨28,4,true,(69397/125000)⟩, ⟨29,0,false,(2983/6250)⟩, ⟨30,3,true,(70691/125000)⟩, ⟨31,12,false,(151033/500000)⟩, ⟨41,5,false,(104651/125000)⟩, ⟨33,5,true,(70691/125000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state74, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hCFP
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
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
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
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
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
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  exact coordinate_bounds p hbox hs hstate74


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (8,9,6) true, Bracket.fact (8,9,7) false, Bracket.fact (1,7,8) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (3,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-236882299/1562500000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-4335070489/15625000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 6 true
            [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((805678201/31250000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-10315649287/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-100382488259/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-11680635127/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((102918381/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-65882800997/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((-44308607193/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-35540370617/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-6805534347/31250000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((33652513651/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-141773198371/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-73292001287/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-3785022153/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-514535437/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-54718419643/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((408194889/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb18 := (Bracket.fact (1,7,8) false) :: tb17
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

def seeds : List Endpoint := [⟨158, false, (364854981167/500000000000)⟩, ⟨459, false, (78323306487/250000000000)⟩, ⟨145, false, (54309/125000)⟩, ⟨359, false, (145164114001/250000000000)⟩, ⟨358, false, (2070269983/5000000000)⟩, ⟨345, false, (10756861613/25000000000)⟩, ⟨129, false, (19044713141/62500000000)⟩, ⟨259, false, (285221/500000)⟩, ⟨258, false, (199102208881/250000000000)⟩, ⟨125, false, (40373484599/62500000000)⟩, ⟨124, false, (20486959847/25000000000)⟩, ⟨235, false, (7693/12500)⟩, ⟨234, false, (2737407883/6250000000)⟩, ⟨58, false, (84117912643/100000000000)⟩, ⟨15, false, (7319799501/15625000000)⟩, ⟨48, false, (560991/1000000)⟩, ⟨45, false, (2368896093/3906250000)⟩, ⟨38, false, (10613681837/25000000000)⟩, ⟨35, false, (46788014867/62500000000)⟩, ⟨29, false, (19192053017/62500000000)⟩, ⟨28, false, (2324919873/5000000000)⟩, ⟨25, false, (1564829767/3125000000)⟩, ⟨23, false, (22948219/78125000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (5554902991/50000000000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (3521190527/6250000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (70691/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (96400709337/250000000000)⟩, ⟨127, true, (6805534347/31250000000)⟩, ⟨126, true, (35540370617/125000000000)⟩, ⟨258, true, (22114702271/50000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (70691/125000)⟩, ⟨245, true, (101170451581/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (4648/15625)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (87264770189/250000000000)⟩, ⟨15, true, (93/1000)⟩, ⟨45, true, (88979809279/250000000000)⟩, ⟨35, true, (181735141/312500000)⟩, ⟨34, true, (3227109629/7812500000)⟩, ⟨28, true, (38436747873/250000000000)⟩, ⟨27, true, (4108716879/31250000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (364891441/1562500000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (364854981167/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((364854981167/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (78323306487/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((78323306487/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (54309/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((54309/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (145164114001/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((145164114001/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (2070269983/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((2070269983/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (10756861613/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((10756861613/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (19044713141/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((19044713141/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (285221/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((285221/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (199102208881/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((199102208881/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (40373484599/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((40373484599/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (20486959847/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((20486959847/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (7693/12500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((7693/12500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (2737407883/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((2737407883/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (84117912643/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((84117912643/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (7319799501/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((7319799501/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (560991/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((560991/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (2368896093/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((2368896093/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (10613681837/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((10613681837/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (46788014867/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((46788014867/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (19192053017/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((19192053017/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (2324919873/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((2324919873/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (1564829767/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((1564829767/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (22948219/78125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((22948219/78125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (5554902991/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-5554902991/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (3521190527/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-3521190527/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (70691/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-70691/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (96400709337/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-96400709337/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,7) false (6805534347/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-6805534347/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,6) false (35540370617/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
              [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-35540370617/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,5,8) false (22114702271/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 8 true
              [(1,[4, 11]), (-1,[1, 11]), (-1,[10]), (1,[1])] ((-22114702271/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (70691/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-70691/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (101170451581/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-101170451581/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,5) true (4648/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-4648/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,6) false (87264770189/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 6 true
              [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((-87264770189/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (88979809279/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-88979809279/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (181735141/312500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-181735141/312500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (3227109629/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3227109629/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (38436747873/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-38436747873/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (4108716879/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-4108716879/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (364891441/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-364891441/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,5,8) 6
def clause : Clause := [[(1,[358]), (-1,[356]), (-1,[568]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,5,1,9⟩
def clause : Clause := [[(-1,[25, 19]), (-1,[12, 59]), (1,[29, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(-1,[245, 126]), (1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,5,6⟩
def clause : Clause := [[(-1,[234, 356]), (-1,[235, 346]), (1,[236, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(1,[345, 136]), (-1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,5,6⟩
def clause : Clause := [[(1,[234, 456]), (-1,[245, 346]), (-1,[246, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(1,[25, 457]), (-1,[45, 257]), (-1,[57, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,2,1,7⟩
def clause : Clause := [[(1,[25, 157]), (-1,[15, 257]), (-1,[57, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,2,6,7⟩
def clause : Clause := [[(1,[25, 567]), (-1,[56, 257]), (-1,[57, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,0,2,5,9⟩
def clause : Clause := [[(-1,[12, 159]), (1,[15, 129]), (-1,[19, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,0,2,7,9⟩
def clause : Clause := [[(-1,[12, 179]), (1,[17, 129]), (-1,[19, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(1,[67, 358]), (-1,[678, 35]), (-1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 5 8 0 4 1 7
def clause : Clause := [[(-1,[14, 578]), (-1,[147, 58]), (-1,[17, 458]), (1,[47, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 8 0 2 5 7
def clause : Clause := [[(-1,[25, 678]), (-1,[257, 68]), (-1,[57, 268]), (1,[27, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(-1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 9 2 5 1 8
def clause : Clause := [[(-1,[125, 789]), (1,[158, 279]), (-1,[128, 579]), (-1,[258, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(-1,[245]), (1,[256]), (-1,[246]), (1,[456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,5,6,8)
def clause : Clause := [[(-1,[356]), (-1,[368]), (1,[358]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.supportQuad (4,5,9,1) [7] true 0
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.supportPent (2,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨3,2,4,1,7⟩
def clause : Clause := [[(-1,[234, 137]), (-1,[123, 347]), (1,[237, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨3,2,1,7,8⟩
def clause : Clause := [[(-1,[123, 378]), (1,[237, 138]), (-1,[238, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (-1,[124, 347]), (1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨4,2,3,6,7⟩
def clause : Clause := [[(1,[234, 467]), (-1,[246, 347]), (-1,[247, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨4,3,5,1,6⟩
def clause : Clause := [[(-1,[345, 146]), (1,[134, 456]), (-1,[346, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨5,0,2,3,6⟩
def clause : Clause := [[(-1,[25, 356]), (1,[35, 256]), (-1,[56, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨1,0,3,5,8⟩
def clause : Clause := [[(-1,[13, 158]), (-1,[15, 138]), (1,[18, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(-1,[26, 456]), (1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨6,0,4,7,8⟩
def clause : Clause := [[(-1,[46, 678]), (1,[67, 468]), (-1,[68, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [[(-1,[56, 678]), (1,[67, 568]), (-1,[68, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(1,[236, 146]), (-1,[246, 136]), (-1,[126, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(-1,[236, 156]), (1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (1,[256, 146]), (-1,[126, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨6,3,4,5,7⟩
def clause : Clause := [[(-1,[346, 567]), (-1,[356, 467]), (1,[367, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨6,3,4,5,8⟩
def clause : Clause := [[(-1,[346, 568]), (-1,[356, 468]), (1,[368, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨7,0,2,3,6⟩
def clause : Clause := [[(-1,[27, 367]), (1,[37, 267]), (-1,[67, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨7,0,2,3,8⟩
def clause : Clause := [[(-1,[27, 378]), (1,[37, 278]), (-1,[78, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨7,0,2,5,6⟩
def clause : Clause := [[(1,[27, 567]), (-1,[57, 267]), (-1,[67, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨7,0,2,5,8⟩
def clause : Clause := [[(1,[27, 578]), (-1,[57, 278]), (-1,[78, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(-1,[347, 157]), (-1,[357, 147]), (1,[137, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨7,5,1,6,9⟩
def clause : Clause := [[(-1,[157, 679]), (-1,[567, 179]), (1,[579, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 0 1 3 5 6 8
def clause : Clause := [[(-1,[356, 18]), (-1,[568, 13]), (-1,[368, 15]), (1,[358, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 0 1 5 6 7 9
def clause : Clause := [[(-1,[567, 19]), (-1,[679, 15]), (-1,[579, 16]), (1,[569, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 0 7 2 3 1 6
def clause : Clause := [[(-1,[123, 67]), (-1,[136, 27]), (1,[126, 37]), (-1,[236, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (-1,[135, 246]), (1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 2 6 4 5 1 7
def clause : Clause := [[(1,[145, 267]), (-1,[157, 246]), (-1,[147, 256]), (-1,[457, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (4,5,9,1) [7] true 0 (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C48.terms (by simpa [C48.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C49.terms (by simpa [C49.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C50.terms (by
      have h := p.upper_area.1
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C51.terms (by
      have h := p.upper_area.2
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [65, 58, 46], ⟨25, true, (158739/500000)⟩⟩, ⟨.polynomial 0, [22, 59, 47], ⟨27, false, (157373/500000)⟩⟩, ⟨.polynomial 1, [48, 45, 31], ⟨125, true, (403777/1000000)⟩⟩, ⟨.polynomial 2, [42, 40, 37], ⟨345, true, (148549/500000)⟩⟩, ⟨.polynomial 2, [9, 43, 41], ⟨456, false, (9771/40000)⟩⟩, ⟨.polynomial 3, [9, 42, 41], ⟨568, false, (114027/500000)⟩⟩, ⟨.polynomial 4, [74, 66, 72, 68, 27], ⟨13, true, (125279/1000000)⟩⟩, ⟨.polynomial 5, [6, 62, 73, 63, 26], ⟨15, true, (124317/1000000)⟩⟩]
def state0 : List Endpoint := [⟨15, true, (124317/1000000)⟩, ⟨13, true, (125279/1000000)⟩, ⟨568, false, (114027/500000)⟩, ⟨456, false, (9771/40000)⟩, ⟨345, true, (148549/500000)⟩, ⟨125, true, (403777/1000000)⟩, ⟨27, false, (157373/500000)⟩, ⟨25, true, (158739/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 6, [58, 52, 56, 5, 18], ⟨256, true, (18623/100000)⟩⟩, ⟨.polynomial 7, [72, 46, 71, 48, 14], ⟨36, true, (107489/500000)⟩⟩, ⟨.polynomial 8, [63, 47, 62, 49, 15], ⟨236, true, (124599/1000000)⟩⟩, ⟨.polynomial 9, [51, 48, 50, 49, 16], ⟨136, true, (48801/200000)⟩⟩, ⟨.polynomial 10, [62, 51, 60, 8, 24], ⟨456, true, (149013/1000000)⟩⟩, ⟨.polynomial 11, [62, 52, 61, 53, 25], ⟨146, true, (240163/1000000)⟩⟩, ⟨.polynomial 12, [76, 60, 72, 66, 35], ⟨357, true, (32651/200000)⟩⟩, ⟨.polynomial 13, [76, 61, 73, 65, 36], ⟨457, true, (141261/1000000)⟩⟩]
def state1 : List Endpoint := [⟨457, true, (141261/1000000)⟩, ⟨357, true, (32651/200000)⟩, ⟨146, true, (240163/1000000)⟩, ⟨456, true, (149013/1000000)⟩, ⟨136, true, (48801/200000)⟩, ⟨236, true, (124599/1000000)⟩, ⟨36, true, (107489/500000)⟩, ⟨256, true, (18623/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [8, 62, 74, 13, 37], ⟨157, true, (98079/1000000)⟩⟩, ⟨.polynomial 15, [76, 63, 75, 8, 38], ⟨567, true, (19883/200000)⟩⟩, ⟨.polynomial 16, [76, 63, 75, 64, 39], ⟨578, true, (52759/250000)⟩⟩, ⟨.polynomial 17, [85, 50, 74, 68, 25], ⟨14, true, (25123/125000)⟩⟩, ⟨.polynomial 18, [86, 48, 75, 17, 26], ⟨15, true, (151617/1000000)⟩⟩, ⟨.polynomial 19, [87, 47, 76, 64, 27], ⟨17, true, (1897/20000)⟩⟩, ⟨.polynomial 20, [15, 50, 77, 60, 36], ⟨139, true, (68357/500000)⟩⟩, ⟨.polynomial 21, [80, 48, 77, 4, 17], ⟨78, true, (23067/62500)⟩⟩]
def state2 : List Endpoint := [⟨78, true, (23067/62500)⟩, ⟨139, true, (68357/500000)⟩, ⟨17, true, (1897/20000)⟩, ⟨15, true, (151617/1000000)⟩, ⟨14, true, (25123/125000)⟩, ⟨578, true, (52759/250000)⟩, ⟨567, true, (19883/200000)⟩, ⟨157, true, (98079/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [49, 86, 0, 61, 78, 9, 28], ⟨67, true, (125093/500000)⟩⟩, ⟨.polynomial 23, [24, 57, 71, 5, 83, 74, 27], ⟨27, true, (232031/1000000)⟩⟩, ⟨.polynomial 24, [94, 13, 88, 74, 25, 65, 37], ⟨46, true, (158371/1000000)⟩⟩, ⟨.polynomial 25, [7, 8, 59, 84, 5, 60, 27], ⟨47, true, (79331/500000)⟩⟩, ⟨.polynomial 26, [27, 53, 74, 82, 86, 69, 26], ⟨568, true, (29753/200000)⟩⟩, ⟨.polynomial 27, [91, 54, 14, 83, 87, 65, 23], ⟨37, true, (42707/125000)⟩⟩, ⟨.polynomial 28, [68, 53, 58, 65, 7, 11, 33], ⟨178, true, (5769/31250)⟩⟩, ⟨.polynomial 29, [28, 54, 73, 58, 76, 57, 31], ⟨279, true, (78487/500000)⟩⟩]
def state3 : List Endpoint := [⟨279, true, (78487/500000)⟩, ⟨178, true, (5769/31250)⟩, ⟨37, true, (42707/125000)⟩, ⟨568, true, (29753/200000)⟩, ⟨47, true, (79331/500000)⟩, ⟨46, true, (158371/1000000)⟩, ⟨27, true, (232031/1000000)⟩, ⟨67, true, (125093/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨279, true, (78487/500000)⟩, ⟨178, true, (5769/31250)⟩, ⟨37, true, (42707/125000)⟩, ⟨568, true, (29753/200000)⟩, ⟨47, true, (79331/500000)⟩, ⟨46, true, (158371/1000000)⟩, ⟨27, true, (232031/1000000)⟩, ⟨67, true, (125093/500000)⟩, ⟨15, true, (151617/1000000)⟩, ⟨14, true, (25123/125000)⟩, ⟨567, true, (19883/200000)⟩, ⟨157, true, (98079/1000000)⟩, ⟨457, true, (141261/1000000)⟩, ⟨357, true, (32651/200000)⟩, ⟨146, true, (240163/1000000)⟩, ⟨456, true, (149013/1000000)⟩, ⟨136, true, (48801/200000)⟩, ⟨236, true, (124599/1000000)⟩, ⟨36, true, (107489/500000)⟩, ⟨456, false, (9771/40000)⟩, ⟨27, false, (157373/500000)⟩, ⟨459, false, (78323306487/250000000000)⟩, ⟨359, false, (145164114001/250000000000)⟩, ⟨358, false, (2070269983/5000000000)⟩, ⟨345, false, (10756861613/25000000000)⟩, ⟨259, false, (285221/500000)⟩, ⟨258, false, (199102208881/250000000000)⟩, ⟨125, false, (40373484599/62500000000)⟩, ⟨235, false, (7693/12500)⟩, ⟨234, false, (2737407883/6250000000)⟩, ⟨58, false, (84117912643/100000000000)⟩, ⟨48, false, (560991/1000000)⟩, ⟨45, false, (2368896093/3906250000)⟩, ⟨38, false, (10613681837/25000000000)⟩, ⟨35, false, (46788014867/62500000000)⟩, ⟨29, false, (19192053017/62500000000)⟩, ⟨28, false, (2324919873/5000000000)⟩, ⟨25, false, (1564829767/3125000000)⟩, ⟨23, false, (22948219/78125000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (3521190527/6250000000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (6805534347/31250000000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (70691/125000)⟩, ⟨245, true, (101170451581/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (4648/15625)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨28, true, (38436747873/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (364891441/1562500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 27, 30, 33, 35, 36, 37, 39, 40, 41, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 59, 60, 62, 64, 65, 68, 69, 70, 71, 73, 75, 78, 79, 80, 81, 82, 83, 84, 86, 87, 89, 90, 96, 98, 99, 100] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [6, 62, 52], ⟨25, true, (418031/1000000)⟩⟩, ⟨.polynomial 31, [3, 63, 14], ⟨35, true, (597911/1000000)⟩⟩, ⟨.polynomial 32, [6, 64, 14], ⟨45, true, (392923/1000000)⟩⟩, ⟨.polynomial 33, [8, 62, 46], ⟨48, true, (344371/1000000)⟩⟩, ⟨.polynomial 34, [66, 11, 14], ⟨56, true, (442601/1000000)⟩⟩, ⟨.polynomial 35, [12, 64, 45], ⟨78, true, (218093/500000)⟩⟩, ⟨.polynomial 36, [23, 60, 55], ⟨234, true, (310599/1000000)⟩⟩, ⟨.polynomial 37, [63, 61, 26], ⟨256, true, (126703/500000)⟩⟩]
def state4 : List Endpoint := [⟨256, true, (126703/500000)⟩, ⟨234, true, (310599/1000000)⟩, ⟨78, true, (218093/500000)⟩, ⟨56, true, (442601/1000000)⟩, ⟨48, true, (344371/1000000)⟩, ⟨45, true, (392923/1000000)⟩, ⟨35, true, (597911/1000000)⟩, ⟨25, true, (418031/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [60, 59, 19], ⟨125, true, (51107/125000)⟩⟩, ⟨.polynomial 39, [1, 59, 12], ⟨258, true, (495171/1000000)⟩⟩, ⟨.polynomial 40, [62, 10, 51], ⟨259, true, (171487/500000)⟩⟩, ⟨.polynomial 41, [60, 58, 26], ⟨345, true, (335013/1000000)⟩⟩, ⟨.polynomial 42, [61, 28, 26], ⟨134, true, (36073/62500)⟩⟩, ⟨.polynomial 43, [60, 59, 16], ⟨358, true, (66953/200000)⟩⟩, ⟨.polynomial 44, [26, 58, 25], ⟨145, true, (16617/50000)⟩⟩, ⟨.polynomial 45, [0, 36], ⟨149, true, (13931/100000)⟩⟩]
def state5 : List Endpoint := [⟨149, true, (13931/100000)⟩, ⟨145, true, (16617/50000)⟩, ⟨358, true, (66953/200000)⟩, ⟨134, true, (36073/62500)⟩, ⟨345, true, (335013/1000000)⟩, ⟨259, true, (171487/500000)⟩, ⟨258, true, (495171/1000000)⟩, ⟨125, true, (51107/125000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [5, 53], ⟨59, true, (43773/250000)⟩⟩, ⟨.polynomial 47, [16, 42], ⟨29, true, (184929/1000000)⟩⟩, ⟨.polynomial 48, [11], ⟨123, true, (310599/1000000)⟩⟩, ⟨.polynomial 49, [27], ⟨13, true, (151617/1000000)⟩⟩, ⟨.polynomial 50, [5], ⟨134, false, (33383/50000)⟩⟩, ⟨.polynomial 50, [8], ⟨145, false, (26427/62500)⟩⟩, ⟨.polynomial 51, [10], ⟨135, false, (664987/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [60, 75, 85, 29, 89, 57], ⟨37, false, (453269/1000000)⟩⟩]
def state6 : List Endpoint := [⟨37, false, (453269/1000000)⟩, ⟨135, false, (664987/1000000)⟩, ⟨145, false, (26427/62500)⟩, ⟨134, false, (33383/50000)⟩, ⟨13, true, (151617/1000000)⟩, ⟨123, true, (310599/1000000)⟩, ⟨29, true, (184929/1000000)⟩, ⟨59, true, (43773/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 0,4, true⟩, [61, 76, 86, 30, 89, 56], ⟨47, false, (337807/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [62, 77, 87, 31, 88, 55], ⟨78, false, (500173/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [63, 78, 88, 32, 64, 54], ⟨237, false, (441391/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,8, true⟩, [64, 79, 89, 33, 63, 53], ⟨278, false, (117389/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [65, 80, 90, 34, 26, 86], ⟨357, true, (166293/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [66, 81, 91, 35, 9, 10, 6], ⟨137, false, (41517/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [67, 82, 92, 36, 48, 47, 77], ⟨367, true, (60761/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [68, 83, 93, 37, 28, 87], ⟨457, true, (148133/1000000)⟩⟩]
def state7 : List Endpoint := [⟨457, true, (148133/1000000)⟩, ⟨367, true, (60761/500000)⟩, ⟨137, false, (41517/125000)⟩, ⟨357, true, (166293/1000000)⟩, ⟨278, false, (117389/200000)⟩, ⟨237, false, (441391/1000000)⟩, ⟨78, false, (500173/1000000)⟩, ⟨47, false, (337807/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,1, false⟩, [69, 84, 94, 38, 41, 87, 10], ⟨147, false, (61707/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [70, 85, 95, 39, 29, 86, 78], ⟨478, true, (174229/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,1, false⟩, [71, 86, 96, 40, 42, 25], ⟨157, true, (26023/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,6, true⟩, [72, 87, 97, 41, 30, 27], ⟨567, true, (8079/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [73, 88, 98, 42, 97, 26], ⟨578, true, (27607/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,9, false⟩, [74, 89, 99, 43, 20, 26], ⟨579, true, (12027/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [72, 9, 100, 40, 71, 61], ⟨378, false, (367017/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [71, 7, 101, 43, 99, 23, 81], ⟨179, true, (100101/1000000)⟩⟩]
def state8 : List Endpoint := [⟨179, true, (100101/1000000)⟩, ⟨378, false, (367017/1000000)⟩, ⟨579, true, (12027/125000)⟩, ⟨578, true, (27607/125000)⟩, ⟨567, true, (8079/62500)⟩, ⟨157, true, (26023/250000)⟩, ⟨478, true, (174229/1000000)⟩, ⟨147, false, (61707/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨179, true, (100101/1000000)⟩, ⟨378, false, (367017/1000000)⟩, ⟨579, true, (12027/125000)⟩, ⟨578, true, (27607/125000)⟩, ⟨567, true, (8079/62500)⟩, ⟨157, true, (26023/250000)⟩, ⟨478, true, (174229/1000000)⟩, ⟨147, false, (61707/500000)⟩, ⟨457, true, (148133/1000000)⟩, ⟨367, true, (60761/500000)⟩, ⟨137, false, (41517/125000)⟩, ⟨278, false, (117389/200000)⟩, ⟨237, false, (441391/1000000)⟩, ⟨78, false, (500173/1000000)⟩, ⟨47, false, (337807/1000000)⟩, ⟨37, false, (453269/1000000)⟩, ⟨135, false, (664987/1000000)⟩, ⟨145, false, (26427/62500)⟩, ⟨134, false, (33383/50000)⟩, ⟨123, true, (310599/1000000)⟩, ⟨29, true, (184929/1000000)⟩, ⟨59, true, (43773/250000)⟩, ⟨145, true, (16617/50000)⟩, ⟨358, true, (66953/200000)⟩, ⟨134, true, (36073/62500)⟩, ⟨345, true, (335013/1000000)⟩, ⟨125, true, (51107/125000)⟩, ⟨234, true, (310599/1000000)⟩, ⟨78, true, (218093/500000)⟩, ⟨45, true, (392923/1000000)⟩, ⟨25, true, (418031/1000000)⟩, ⟨178, true, (5769/31250)⟩, ⟨37, true, (42707/125000)⟩, ⟨46, true, (158371/1000000)⟩, ⟨67, true, (125093/500000)⟩, ⟨27, false, (157373/500000)⟩, ⟨459, false, (78323306487/250000000000)⟩, ⟨359, false, (145164114001/250000000000)⟩, ⟨358, false, (2070269983/5000000000)⟩, ⟨345, false, (10756861613/25000000000)⟩, ⟨258, false, (199102208881/250000000000)⟩, ⟨125, false, (40373484599/62500000000)⟩, ⟨234, false, (2737407883/6250000000)⟩, ⟨58, false, (84117912643/100000000000)⟩, ⟨48, false, (560991/1000000)⟩, ⟨35, false, (46788014867/62500000000)⟩, ⟨29, false, (19192053017/62500000000)⟩, ⟨25, false, (1564829767/3125000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (3521190527/6250000000)⟩, ⟨346, true, (93/1000)⟩, ⟨127, true, (6805534347/31250000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (70691/125000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨28, true, (38436747873/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (364891441/1562500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 31, 33, 34, 37, 39, 41, 42, 45, 47, 60, 61, 62, 63, 64, 66, 67, 69, 70, 71, 74, 75, 77, 79, 80, 83, 84, 85, 86, 87, 88, 89, 91, 92, 94, 95, 97, 99, 100, 102, 103, 104, 105, 106] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [44, 50, 62, 33, 68, 27, 61], ⟨236, true, (129073/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,2, false⟩, [44, 4, 29, 65, 31, 66], ⟨27, true, (58441/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [45, 5, 30, 66, 47, 25], ⟨357, false, (30081/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [46, 6, 31, 67, 46], ⟨578, false, (155997/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, false⟩, [17, 53, 66, 38, 34, 62, 44], ⟨256, false, (405229/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,7, false⟩, [18, 54, 67, 39, 3, 16], ⟨267, false, (81303/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [19, 55, 68, 40, 35, 14, 58], ⟨456, true, (159017/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,7, true⟩, [20, 56, 69, 41, 71, 3], ⟨567, false, (178681/1000000)⟩⟩]
def state9 : List Endpoint := [⟨567, false, (178681/1000000)⟩, ⟨456, true, (159017/1000000)⟩, ⟨267, false, (81303/250000)⟩, ⟨256, false, (405229/1000000)⟩, ⟨578, false, (155997/500000)⟩, ⟨357, false, (30081/125000)⟩, ⟨27, true, (58441/250000)⟩, ⟨236, true, (129073/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [50, 64, 67, 7, 68, 32], ⟨146, true, (48527/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [51, 65, 68, 8, 35, 64, 31], ⟨156, true, (397647/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [51, 15, 67, 68, 37, 35, 34], ⟨347, true, (357207/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [50, 4, 65, 67, 79, 78, 41], ⟨26, true, (96813/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,7, false⟩, [51, 5, 66, 68, 27, 26, 76], ⟨67, false, (155121/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [52, 6, 67, 69, 32, 73, 39], ⟨126, true, (386937/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,1, true⟩, [53, 7, 68, 70, 38, 69], ⟨136, true, (246521/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 4,1, true⟩, [54, 8, 69, 71, 33, 37], ⟨146, false, (307211/1000000)⟩⟩]
def state10 : List Endpoint := [⟨146, false, (307211/1000000)⟩, ⟨136, true, (246521/1000000)⟩, ⟨126, true, (386937/1000000)⟩, ⟨67, false, (155121/500000)⟩, ⟨26, true, (96813/500000)⟩, ⟨347, true, (357207/1000000)⟩, ⟨156, true, (397647/1000000)⟩, ⟨146, true, (48527/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 5,8, false⟩, [55, 9, 70, 72, 54, 68], ⟨568, false, (42993/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,9, true⟩, [56, 10, 71, 73, 54, 53], ⟨569, false, (79473/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 1,7, false⟩, [57, 11, 72, 74, 28, 25, 23], ⟨167, false, (6023/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [37, 10, 4, 75, 46, 38], ⟨236, true, (78973/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [21, 69, 73, 29, 45, 28, 72], ⟨456, true, (33659/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,7, false⟩, [22, 70, 74, 30, 10, 27], ⟨467, true, (74101/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [39, 27, 73, 30, 46, 77], ⟨137, true, (266001/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,2, false⟩, [5, 71, 25, 27, 53, 11, 43], ⟨27, true, (24159/100000)⟩⟩]
def state11 : List Endpoint := [⟨27, true, (24159/100000)⟩, ⟨137, true, (266001/1000000)⟩, ⟨467, true, (74101/500000)⟩, ⟨456, true, (33659/200000)⟩, ⟨236, true, (78973/500000)⟩, ⟨167, false, (6023/31250)⟩, ⟨569, false, (79473/200000)⟩, ⟨568, false, (42993/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨27, true, (24159/100000)⟩, ⟨137, true, (266001/1000000)⟩, ⟨467, true, (74101/500000)⟩, ⟨456, true, (33659/200000)⟩, ⟨236, true, (78973/500000)⟩, ⟨167, false, (6023/31250)⟩, ⟨569, false, (79473/200000)⟩, ⟨568, false, (42993/200000)⟩, ⟨146, false, (307211/1000000)⟩, ⟨136, true, (246521/1000000)⟩, ⟨126, true, (386937/1000000)⟩, ⟨67, false, (155121/500000)⟩, ⟨26, true, (96813/500000)⟩, ⟨156, true, (397647/1000000)⟩, ⟨146, true, (48527/200000)⟩, ⟨567, false, (178681/1000000)⟩, ⟨267, false, (81303/250000)⟩, ⟨256, false, (405229/1000000)⟩, ⟨357, false, (30081/125000)⟩, ⟨179, true, (100101/1000000)⟩, ⟨578, true, (27607/125000)⟩, ⟨567, true, (8079/62500)⟩, ⟨157, true, (26023/250000)⟩, ⟨457, true, (148133/1000000)⟩, ⟨367, true, (60761/500000)⟩, ⟨137, false, (41517/125000)⟩, ⟨237, false, (441391/1000000)⟩, ⟨78, false, (500173/1000000)⟩, ⟨37, false, (453269/1000000)⟩, ⟨135, false, (664987/1000000)⟩, ⟨134, false, (33383/50000)⟩, ⟨123, true, (310599/1000000)⟩, ⟨59, true, (43773/250000)⟩, ⟨78, true, (218093/500000)⟩, ⟨178, true, (5769/31250)⟩, ⟨37, true, (42707/125000)⟩, ⟨67, true, (125093/500000)⟩, ⟨27, false, (157373/500000)⟩, ⟨358, false, (2070269983/5000000000)⟩, ⟨345, false, (10756861613/25000000000)⟩, ⟨125, false, (40373484599/62500000000)⟩, ⟨234, false, (2737407883/6250000000)⟩, ⟨35, false, (46788014867/62500000000)⟩, ⟨29, false, (19192053017/62500000000)⟩, ⟨25, false, (1564829767/3125000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (3521190527/6250000000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (70691/125000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 21, 24, 27, 28, 29, 32, 33, 34, 36, 37, 39, 40, 42, 43, 45, 52, 55, 56, 58, 59, 62, 63, 65, 66, 69, 70, 71, 72, 73, 75, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 90] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 0, [0, 58, 52], ⟨25, true, (42759/100000)⟩⟩, ⟨.polynomial 52, [59, 37, 22], ⟨56, true, (9449/20000)⟩⟩, ⟨.polynomial 53, [60, 35, 22], ⟨58, true, (375021/500000)⟩⟩, ⟨.polynomial 54, [7, 56, 54], ⟨234, true, (171973/500000)⟩⟩, ⟨.polynomial 2, [55, 53, 7], ⟨345, true, (70859/200000)⟩⟩, ⟨.polynomial 55, [56, 14, 19], ⟨134, true, (145539/250000)⟩⟩, ⟨.polynomial 56, [57, 30, 8], ⟨347, true, (90681/250000)⟩⟩, ⟨.polynomial 57, [31, 55, 53], ⟨378, true, (153761/500000)⟩⟩]
def state12 : List Endpoint := [⟨378, true, (153761/500000)⟩, ⟨347, true, (90681/250000)⟩, ⟨134, true, (145539/250000)⟩, ⟨345, true, (70859/200000)⟩, ⟨234, true, (171973/500000)⟩, ⟨58, true, (375021/500000)⟩, ⟨56, true, (9449/20000)⟩, ⟨25, true, (42759/100000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 58, [31, 55, 30], ⟨145, true, (13809/40000)⟩⟩, ⟨.polynomial 59, [31, 29, 43], ⟨158, true, (127389/250000)⟩⟩, ⟨.polynomial 5, [9, 67, 69, 42, 53], ⟨15, true, (2852/15625)⟩⟩, ⟨.polynomial 60, [7, 61, 42, 6, 41], ⟨235, true, (455051/1000000)⟩⟩, ⟨.polynomial 61, [8, 13, 43, 5, 42], ⟨237, true, (305771/1000000)⟩⟩, ⟨.polynomial 62, [44, 5, 68, 14, 39], ⟨138, true, (272443/1000000)⟩⟩, ⟨.polynomial 9, [8, 63, 65, 64, 53], ⟨136, true, (247599/1000000)⟩⟩, ⟨.polynomial 11, [69, 66, 68, 9, 23], ⟨234, true, (34743/100000)⟩⟩]
def state13 : List Endpoint := [⟨234, true, (34743/100000)⟩, ⟨136, true, (247599/1000000)⟩, ⟨138, true, (272443/1000000)⟩, ⟨237, true, (305771/1000000)⟩, ⟨235, true, (455051/1000000)⟩, ⟨15, true, (2852/15625)⟩, ⟨158, true, (127389/250000)⟩, ⟨145, true, (13809/40000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 11, [70, 67, 69, 10, 57], ⟨146, true, (121847/500000)⟩⟩, ⟨.polynomial 63, [1, 64, 71, 10, 47], ⟨247, true, (22227/62500)⟩⟩, ⟨.polynomial 64, [71, 11, 0, 69, 59], ⟨467, true, (38133/250000)⟩⟩, ⟨.polynomial 65, [14, 2, 70, 10, 49], ⟨456, true, (177403/1000000)⟩⟩, ⟨.polynomial 66, [19, 69, 18, 8, 37], ⟨35, true, (157167/250000)⟩⟩, ⟨.polynomial 66, [20, 70, 19, 9, 63], ⟨256, true, (21269/62500)⟩⟩, ⟨.polynomial 12, [1, 74, 80, 10, 66], ⟨357, true, (201271/1000000)⟩⟩, ⟨.polynomial 15, [21, 75, 81, 1, 67], ⟨567, true, (150947/1000000)⟩⟩]
def state14 : List Endpoint := [⟨567, true, (150947/1000000)⟩, ⟨357, true, (201271/1000000)⟩, ⟨256, true, (21269/62500)⟩, ⟨35, true, (157167/250000)⟩, ⟨456, true, (177403/1000000)⟩, ⟨467, true, (38133/250000)⟩, ⟨247, true, (22227/62500)⟩, ⟨146, true, (121847/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨567, true, (150947/1000000)⟩, ⟨357, true, (201271/1000000)⟩, ⟨456, true, (177403/1000000)⟩, ⟨467, true, (38133/250000)⟩, ⟨136, true, (247599/1000000)⟩, ⟨138, true, (272443/1000000)⟩, ⟨237, true, (305771/1000000)⟩, ⟨15, true, (2852/15625)⟩, ⟨158, true, (127389/250000)⟩, ⟨378, true, (153761/500000)⟩, ⟨347, true, (90681/250000)⟩, ⟨134, true, (145539/250000)⟩, ⟨345, true, (70859/200000)⟩, ⟨58, true, (375021/500000)⟩, ⟨56, true, (9449/20000)⟩, ⟨167, false, (6023/31250)⟩, ⟨569, false, (79473/200000)⟩, ⟨568, false, (42993/200000)⟩, ⟨146, false, (307211/1000000)⟩, ⟨126, true, (386937/1000000)⟩, ⟨67, false, (155121/500000)⟩, ⟨26, true, (96813/500000)⟩, ⟨156, true, (397647/1000000)⟩, ⟨567, false, (178681/1000000)⟩, ⟨267, false, (81303/250000)⟩, ⟨256, false, (405229/1000000)⟩, ⟨357, false, (30081/125000)⟩, ⟨179, true, (100101/1000000)⟩, ⟨137, false, (41517/125000)⟩, ⟨78, false, (500173/1000000)⟩, ⟨37, false, (453269/1000000)⟩, ⟨135, false, (664987/1000000)⟩, ⟨134, false, (33383/50000)⟩, ⟨123, true, (310599/1000000)⟩, ⟨78, true, (218093/500000)⟩, ⟨37, true, (42707/125000)⟩, ⟨27, false, (157373/500000)⟩, ⟨358, false, (2070269983/5000000000)⟩, ⟨125, false, (40373484599/62500000000)⟩, ⟨35, false, (46788014867/62500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (3521190527/6250000000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 4, 5, 9, 10, 11, 13, 14, 16, 17, 18, 19, 21, 22, 29, 30, 31, 32, 34, 35, 36, 37, 39, 40, 41, 42, 43, 49, 51, 52, 53, 54, 55, 57, 59, 61, 62, 64, 66, 69, 70, 71, 73, 74, 75, 76, 77, 80, 81, 82, 83] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 67, [7, 1, 50, 44, 39], ⟨157, true, (14883/125000)⟩⟩, ⟨.polynomial 68, [52, 45, 8, 34, 39], ⟨13, true, (168873/1000000)⟩⟩, ⟨.polynomial 69, [0, 10, 9, 7, 33], ⟨18, true, (102091/500000)⟩⟩, ⟨.polynomial 70, [14, 2, 47, 45, 31], ⟨145, true, (366443/1000000)⟩⟩, ⟨.polynomial 71, [25, 6, 18, 51, 29], ⟨46, true, (193193/1000000)⟩⟩, ⟨.polynomial 72, [0, 46, 53, 8, 25], ⟨468, true, (25909/250000)⟩⟩, ⟨.polynomial 73, [20, 47, 54, 6, 23], ⟨67, true, (269699/1000000)⟩⟩, ⟨.polynomial 73, [21, 48, 55, 7, 27], ⟨568, true, (186873/1000000)⟩⟩]
def state15 : List Endpoint := [⟨568, true, (186873/1000000)⟩, ⟨67, true, (269699/1000000)⟩, ⟨468, true, (25909/250000)⟩, ⟨46, true, (193193/1000000)⟩, ⟨145, true, (366443/1000000)⟩, ⟨18, true, (102091/500000)⟩, ⟨13, true, (168873/1000000)⟩, ⟨157, true, (14883/125000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 74, [55, 12, 27, 53, 26], ⟨236, true, (24011/125000)⟩⟩, ⟨.polynomial 75, [0, 31, 28, 52, 34], ⟨136, true, (55459/200000)⟩⟩, ⟨.polynomial 76, [35, 28, 57, 32, 29], ⟨456, false, (2827/12500)⟩⟩, ⟨.polynomial 77, [56, 11, 54, 14, 0], ⟨367, true, (62397/500000)⟩⟩, ⟨.polynomial 78, [57, 4, 55, 6, 1], ⟨368, true, (119461/1000000)⟩⟩, ⟨.polynomial 79, [48, 59, 63, 19, 39], ⟨27, true, (125101/500000)⟩⟩, ⟨.polynomial 80, [0, 2, 7, 20, 44], ⟨267, true, (125411/500000)⟩⟩, ⟨.polynomial 81, [1, 24, 49, 21, 45], ⟨278, true, (463997/1000000)⟩⟩]
def state16 : List Endpoint := [⟨278, true, (463997/1000000)⟩, ⟨267, true, (125411/500000)⟩, ⟨27, true, (125101/500000)⟩, ⟨368, true, (119461/1000000)⟩, ⟨367, true, (62397/500000)⟩, ⟨456, false, (2827/12500)⟩, ⟨136, true, (55459/200000)⟩, ⟨236, true, (24011/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 82, [66, 1, 9, 62, 39], ⟨27, true, (270921/1000000)⟩⟩, ⟨.polynomial 82, [67, 2, 10, 63, 53], ⟨567, true, (153801/1000000)⟩⟩, ⟨.polynomial 83, [68, 2, 52, 64, 54], ⟨578, true, (132991/500000)⟩⟩, ⟨.polynomial 84, [29, 18, 20, 61, 47], ⟨457, true, (93193/500000)⟩⟩, ⟨.polynomial 85, [19, 60, 2, 47, 35], ⟨579, true, (13733/100000)⟩⟩, ⟨.polynomial 21, [34, 62, 69, 2, 50], ⟨568, true, (37783/200000)⟩⟩, ⟨.polynomial 86, [65, 19, 0, 20, 9, 29, 59], ⟨16, true, (43893/250000)⟩⟩, ⟨.polynomial 87, [5, 72, 63, 30, 2, 0, 39], ⟨17, true, (139393/1000000)⟩⟩]
def state17 : List Endpoint := [⟨17, true, (139393/1000000)⟩, ⟨16, true, (43893/250000)⟩, ⟨568, true, (37783/200000)⟩, ⟨579, true, (13733/100000)⟩, ⟨457, true, (93193/500000)⟩, ⟨578, true, (132991/500000)⟩, ⟨567, true, (153801/1000000)⟩, ⟨27, true, (270921/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨17, true, (139393/1000000)⟩, ⟨457, true, (93193/500000)⟩, ⟨27, true, (270921/1000000)⟩, ⟨136, true, (55459/200000)⟩, ⟨236, true, (24011/125000)⟩, ⟨67, true, (269699/1000000)⟩, ⟨145, true, (366443/1000000)⟩, ⟨157, true, (14883/125000)⟩, ⟨345, true, (70859/200000)⟩, ⟨267, false, (81303/250000)⟩, ⟨256, false, (405229/1000000)⟩, ⟨37, false, (453269/1000000)⟩, ⟨134, false, (33383/50000)⟩, ⟨123, true, (310599/1000000)⟩, ⟨147, true, (93/1000)⟩, ⟨135, true, (3521190527/6250000000)⟩, ⟨246, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 4, 7, 14, 15, 17, 20, 23, 36, 48, 49, 54, 56, 57, 66, 68, 71] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 88, [13, 5, 3, 2, 4, 0, 11], ⟨126, true, (204811/500000)⟩⟩, ⟨.polynomial 89, [13, 11, 9, 0, 16, 17, 5], ⟨145, false, (190103/500000)⟩⟩, ⟨.polynomial 89, [10, 1, 8, 6, 17, 18, 14], ⟨256, true, (401269/1000000)⟩⟩, ⟨.polynomial 90, [10, 19, 17, 0, 4, 2, 12], ⟨145, true, (383561/1000000)⟩⟩]
def state18 : List Endpoint := [⟨145, true, (383561/1000000)⟩, ⟨256, true, (401269/1000000)⟩, ⟨145, false, (190103/500000)⟩, ⟨126, true, (204811/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hCFP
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  exact false_of_endpoints (index := areaIndex (4,5,1))
    (l := 0) (u := 2) (low := (383561/1000000)) (high := (190103/500000))
    hstate18 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage2

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
  have hbox := BoundsRpmmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hCFP
  have hbox := Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hCFP
  exact Stage2.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmmmmpm
