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

/-! The scalar contradiction of the CR/FS route Rpmmmmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmmmmpp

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

def facts : List SFact := [Bracket.fact (8,9,6) true, Bracket.fact (8,9,7) false, Bracket.fact (7,8,1) false, Bracket.fact (6,9,0) true, Bracket.fact (5,6,2) false, Bracket.fact (6,9,4) false, Bracket.fact (7,2,4) true, Bracket.fact (7,2,9) false, Bracket.fact (3,7,5) false, Bracket.fact (6,2,1) false, Bracket.fact (6,2,9) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (6,0,4) false, Bracket.fact (2,6,8) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (3,5,6) true] ++ base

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
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb12 := (Bracket.fact (3,7,5) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,2,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (6,0,4) false) :: (Bracket.fact (2,6,8) false) :: tb4
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .central false, .hull 4, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central false, .hull 3, .hull 4, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩]) ht4 (by rfl)
  let tb18 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,2,4) true) :: (Bracket.fact (7,2,9) false) :: tb12
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .hull 5, .central true, .hull 3, false, true⟩, ⟨4, .central false, .hull 2, .hull 5, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht12 (by rfl)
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

def seeds : List Endpoint := [⟨589, false, (44601930313/63001000000)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (279/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (5,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((5983173/13805000))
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
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2908323117/3465055000))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,7,8⟩
def clause : Clause := [[(-1,[35, 78]), (1,[37, 58]), (-1,[38, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,1,9⟩
def clause : Clause := [[(-1,[35, 139]), (-1,[13, 359]), (1,[39, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,6,7⟩
def clause : Clause := [[(-1,[35, 367]), (1,[36, 357]), (-1,[37, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,5,8,9⟩
def clause : Clause := [[(-1,[345, 389]), (-1,[348, 359]), (1,[349, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,5,6,7,9⟩
def clause : Clause := [[(-1,[356, 379]), (1,[357, 369]), (-1,[359, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,3,7,9⟩
def clause : Clause := [[(1,[35, 579]), (-1,[57, 359]), (-1,[59, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (1,[14, 137]), (-1,[17, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(-1,[347, 157]), (-1,[357, 147]), (1,[137, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨7,3,5,6,9⟩
def clause : Clause := [[(-1,[357, 679]), (-1,[367, 579]), (1,[379, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 2 3 5 6 9
def clause : Clause := [[(-1,[356, 29]), (-1,[569, 23]), (-1,[369, 25]), (1,[359, 26])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 5 2 7 8 9
def clause : Clause := [[(-1,[278, 59]), (-1,[789, 25]), (-1,[289, 57]), (1,[279, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(1,[135, 79]), (-1,[159, 37]), (-1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 1 0 3 5 9
def clause : Clause := [[(-1,[35, 129]), (-1,[359, 12]), (-1,[59, 123]), (1,[39, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 6 0 4 5 8
def clause : Clause := [[(-1,[45, 268]), (-1,[458, 26]), (-1,[58, 246]), (1,[48, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 6 0 5 7 8
def clause : Clause := [[(-1,[57, 368]), (1,[578, 36]), (-1,[78, 356]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(-1,[35, 679]), (1,[359, 67]), (-1,[59, 367]), (-1,[39, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 8 9 0 3 5 7
def clause : Clause := [[(-1,[35, 789]), (-1,[357, 89]), (-1,[57, 389]), (1,[37, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [[(1,[135]), (-1,[139]), (-1,[359]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (3,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (9,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨3,2,5,6,7⟩
def clause : Clause := [[(-1,[235, 367]), (1,[236, 357]), (-1,[237, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (-1,[356, 137]), (1,[357, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨6,3,5,7,8⟩
def clause : Clause := [[(-1,[356, 678]), (-1,[367, 568]), (1,[368, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(1,[37, 579]), (-1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨9,3,5,6,7⟩
def clause : Clause := [[(-1,[359, 679]), (-1,[369, 579]), (1,[379, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨9,3,1,7,8⟩
def clause : Clause := [[(-1,[139, 789]), (1,[379, 189]), (-1,[389, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 2 1 3 5 6 9
def clause : Clause := [[(-1,[356, 129]), (-1,[569, 123]), (-1,[369, 125]), (1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 2 1 3 5 7 9
def clause : Clause := [[(-1,[357, 129]), (-1,[579, 123]), (-1,[379, 125]), (1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (1,[146, 235]), (-1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 3 7 0 5 1 9
def clause : Clause := [[(-1,[15, 379]), (-1,[159, 37]), (-1,[19, 357]), (1,[59, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (1,[567, 134]), (-1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 4 6 2 3 5 1
def clause : Clause := [[(1,[235, 146]), (-1,[135, 246]), (-1,[125, 346]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (1,[135, 279]), (-1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(1,[37]), (1,[79]), (-1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (3,6,7,8)
def clause : Clause := [[(-1,[367]), (1,[378]), (-1,[368]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.supportPent (6,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C92

namespace C93
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C93

namespace C94
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨3,5,1,7,9⟩
def clause : Clause := [[(-1,[135, 379]), (-1,[357, 139]), (1,[359, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨6,0,3,7,8⟩
def clause : Clause := [[(-1,[36, 678]), (1,[67, 368]), (-1,[68, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (1,[256, 146]), (-1,[126, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(1,[37, 157]), (-1,[57, 137]), (-1,[17, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨9,3,1,6,7⟩
def clause : Clause := [[(-1,[139, 679]), (-1,[369, 179]), (1,[379, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 2 5 0 6 8 9
def clause : Clause := [[(-1,[68, 259]), (-1,[689, 25]), (-1,[89, 256]), (1,[69, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 6 9 0 3 5 7
def clause : Clause := [[(-1,[35, 679]), (-1,[357, 69]), (-1,[57, 369]), (1,[37, 569])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 6 9 3 5 1 7
def clause : Clause := [[(-1,[135, 679]), (-1,[157, 369]), (1,[137, 569]), (-1,[357, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause]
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C54.terms (by simpa [C54.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C55.terms (by simpa [C55.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C56.terms (by
      have h := p.upper_area.1
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C93.terms (by
      have h := p.upper_area.2
      norm_num [C93.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [20, 68, 41], ⟨37, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [17, 69, 63], ⟨578, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [10, 43, 31], ⟨137, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [9, 38, 29], ⟨357, false, (566989/1000000)⟩⟩, ⟨.polynomial 3, [10, 45, 30], ⟨379, false, (380989/1000000)⟩⟩, ⟨.polynomial 4, [82, 75, 80, 78, 26], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 5, [79, 68, 78, 74, 22], ⟨37, true, (230777/1000000)⟩⟩, ⟨.polynomial 6, [84, 50, 1, 66, 27], ⟨123, true, (107401/1000000)⟩⟩]
def state0 : List Endpoint := [⟨123, true, (107401/1000000)⟩, ⟨37, true, (230777/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨379, false, (380989/1000000)⟩, ⟨357, false, (566989/1000000)⟩, ⟨137, false, (100899/200000)⟩, ⟨578, false, (100899/200000)⟩, ⟨37, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [81, 47, 2, 48, 16], ⟨39, true, (19703/125000)⟩⟩, ⟨.polynomial 8, [82, 47, 2, 51, 5], ⟨36, true, (30337/200000)⟩⟩, ⟨.polynomial 9, [58, 44, 54, 50, 19], ⟨358, true, (117951/1000000)⟩⟩, ⟨.polynomial 10, [53, 46, 51, 49, 7], ⟨369, true, (129087/1000000)⟩⟩, ⟨.polynomial 11, [82, 53, 80, 55, 32], ⟨157, true, (103239/1000000)⟩⟩, ⟨.polynomial 12, [86, 41, 83, 53, 21], ⟨59, true, (147273/1000000)⟩⟩, ⟨.polynomial 13, [82, 3, 81, 55, 34], ⟨578, true, (14589/62500)⟩⟩, ⟨.polynomial 14, [83, 55, 1, 56, 35], ⟨579, true, (24103/200000)⟩⟩]
def state1 : List Endpoint := [⟨579, true, (24103/200000)⟩, ⟨578, true, (14589/62500)⟩, ⟨59, true, (147273/1000000)⟩, ⟨157, true, (103239/1000000)⟩, ⟨369, true, (129087/1000000)⟩, ⟨358, true, (117951/1000000)⟩, ⟨36, true, (30337/200000)⟩, ⟨39, true, (19703/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [10, 47, 81, 63, 13], ⟨14, true, (1528/15625)⟩⟩, ⟨.polynomial 16, [11, 45, 81, 60, 22], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 17, [74, 5, 72, 49, 22], ⟨127, true, (24241/200000)⟩⟩, ⟨.polynomial 18, [64, 6, 60, 50, 16], ⟨457, true, (4341/40000)⟩⟩, ⟨.polynomial 19, [61, 44, 58, 4, 15], ⟨567, true, (48761/500000)⟩⟩, ⟨.polynomial 20, [12, 49, 85, 61, 36], ⟨139, true, (120003/1000000)⟩⟩, ⟨.polynomial 21, [64, 96, 49, 99, 10, 98, 28], ⟨26, true, (46887/500000)⟩⟩, ⟨.polynomial 22, [73, 9, 45, 99, 72, 91, 39], ⟨279, true, (21217/200000)⟩⟩]
def state2 : List Endpoint := [⟨279, true, (21217/200000)⟩, ⟨26, true, (46887/500000)⟩, ⟨139, true, (120003/1000000)⟩, ⟨567, true, (48761/500000)⟩, ⟨457, true, (4341/40000)⟩, ⟨127, true, (24241/200000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (1528/15625)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [71, 92, 55, 97, 69, 6, 42], ⟨137, true, (97173/500000)⟩⟩, ⟨.polynomial 24, [61, 11, 47, 98, 59, 93, 41], ⟨379, true, (75059/500000)⟩⟩, ⟨.polynomial 25, [54, 16, 4, 95, 66, 92, 34], ⟨69, true, (127929/1000000)⟩⟩, ⟨.polynomial 26, [55, 20, 5, 95, 67, 92, 35], ⟨79, true, (22171/200000)⟩⟩, ⟨.polynomial 27, [101, 80, 68, 103, 14, 20, 40], ⟨39, true, (172639/1000000)⟩⟩, ⟨.polynomial 28, [100, 80, 61, 6, 96, 84, 46], ⟨256, true, (26351/200000)⟩⟩, ⟨.polynomial 29, [98, 67, 92, 72, 97, 68, 28], ⟨36, true, (196509/1000000)⟩⟩, ⟨.polynomial 30, [107, 62, 84, 14, 99, 87, 35], ⟨27, true, (8091/62500)⟩⟩]
def state3 : List Endpoint := [⟨27, true, (8091/62500)⟩, ⟨36, true, (196509/1000000)⟩, ⟨256, true, (26351/200000)⟩, ⟨39, true, (172639/1000000)⟩, ⟨79, true, (22171/200000)⟩, ⟨69, true, (127929/1000000)⟩, ⟨379, true, (75059/500000)⟩, ⟨137, true, (97173/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨27, true, (8091/62500)⟩, ⟨36, true, (196509/1000000)⟩, ⟨256, true, (26351/200000)⟩, ⟨39, true, (172639/1000000)⟩, ⟨79, true, (22171/200000)⟩, ⟨69, true, (127929/1000000)⟩, ⟨379, true, (75059/500000)⟩, ⟨137, true, (97173/500000)⟩, ⟨279, true, (21217/200000)⟩, ⟨139, true, (120003/1000000)⟩, ⟨567, true, (48761/500000)⟩, ⟨457, true, (4341/40000)⟩, ⟨127, true, (24241/200000)⟩, ⟨15, true, (21567/200000)⟩, ⟨579, true, (24103/200000)⟩, ⟨578, true, (14589/62500)⟩, ⟨59, true, (147273/1000000)⟩, ⟨157, true, (103239/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨37, false, (100899/200000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 19, 26, 31, 32, 33, 34, 35, 36, 38, 39, 40, 42, 43, 44, 45, 46, 48, 51, 52, 54, 55, 56, 57, 60, 62, 63, 64, 65, 66, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 80, 84, 85, 87, 88, 89, 90, 92, 93, 95, 96, 99, 100, 105, 106, 107, 108, 109] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [73, 44, 69, 59, 72, 55, 31], ⟨46, true, (131659/1000000)⟩⟩, ⟨.polynomial 32, [70, 43, 14, 55, 19, 12, 28], ⟨47, true, (24219/200000)⟩⟩, ⟨.polynomial 33, [71, 40, 18, 50, 5, 12, 27], ⟨67, true, (63131/500000)⟩⟩, ⟨.polynomial 34, [72, 42, 53, 68, 71, 50, 22], ⟨568, true, (196509/1000000)⟩⟩, ⟨.polynomial 35, [73, 40, 54, 68, 72, 49, 24], ⟨37, true, (237769/1000000)⟩⟩, ⟨.polynomial 36, [5, 73, 63], ⟨25, true, (4929/15625)⟩⟩, ⟨.polynomial 37, [4, 74, 17], ⟨45, true, (16131/50000)⟩⟩, ⟨.polynomial 38, [6, 72, 48], ⟨48, true, (317659/1000000)⟩⟩]
def state4 : List Endpoint := [⟨48, true, (317659/1000000)⟩, ⟨45, true, (16131/50000)⟩, ⟨25, true, (4929/15625)⟩, ⟨37, true, (237769/1000000)⟩, ⟨568, true, (196509/1000000)⟩, ⟨67, true, (63131/500000)⟩, ⟨47, true, (24219/200000)⟩, ⟨46, true, (131659/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [76, 5, 18], ⟨56, true, (19799/62500)⟩⟩, ⟨.polynomial 40, [77, 42, 24], ⟨78, false, (550071/1000000)⟩⟩, ⟨.polynomial 41, [7, 75, 49], ⟨78, true, (156131/500000)⟩⟩, ⟨.polynomial 42, [76, 16, 48], ⟨89, true, (313929/1000000)⟩⟩, ⟨.polynomial 43, [74, 14, 63], ⟨235, true, (63551/200000)⟩⟩, ⟨.polynomial 44, [71, 25, 30], ⟨125, true, (79361/250000)⟩⟩, ⟨.polynomial 45, [41, 63, 35], ⟨139, false, (615901/1000000)⟩⟩, ⟨.polynomial 46, [66, 63, 25], ⟨357, true, (141761/500000)⟩⟩]
def state5 : List Endpoint := [⟨357, true, (141761/500000)⟩, ⟨139, false, (615901/1000000)⟩, ⟨125, true, (79361/250000)⟩, ⟨235, true, (63551/200000)⟩, ⟨89, true, (313929/1000000)⟩, ⟨78, true, (156131/500000)⟩, ⟨78, false, (550071/1000000)⟩, ⟨56, true, (19799/62500)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [41, 22, 30], ⟨357, false, (120589/250000)⟩⟩, ⟨.polynomial 48, [28, 59, 34], ⟨145, true, (76191/250000)⟩⟩, ⟨.polynomial 49, [28, 32, 56], ⟨569, true, (311037/1000000)⟩⟩, ⟨.polynomial 50, [65, 9], ⟨38, true, (6449/50000)⟩⟩, ⟨.polynomial 51, [89, 45], ⟨39, true, (7327/40000)⟩⟩, ⟨.polynomial 52, [67, 4], ⟨358, true, (18431/125000)⟩⟩, ⟨.polynomial 53, [3, 45], ⟨469, true, (82339/500000)⟩⟩, ⟨.polynomial 54, [86], ⟨123, true, (279/1000)⟩⟩]
def state6 : List Endpoint := [⟨123, true, (279/1000)⟩, ⟨469, true, (82339/500000)⟩, ⟨358, true, (18431/125000)⟩, ⟨39, true, (7327/40000)⟩, ⟨38, true, (6449/50000)⟩, ⟨569, true, (311037/1000000)⟩, ⟨145, true, (76191/250000)⟩, ⟨357, false, (120589/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [37], ⟨13, true, (21567/200000)⟩⟩, ⟨.polynomial 56, [7], ⟨134, false, (173809/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [61, 77, 17, 27, 18, 79, 69], ⟨468, true, (116837/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [62, 11, 95, 22, 62], ⟨37, false, (499973/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [63, 12, 96, 23, 8, 61], ⟨78, false, (486287/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [64, 13, 97, 24, 4, 56], ⟨137, false, (465091/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [65, 14, 98, 25, 64, 56], ⟨378, false, (255739/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,5, false⟩, [66, 15, 99, 26, 24, 87], ⟨457, true, (117463/1000000)⟩⟩]
def state7 : List Endpoint := [⟨457, true, (117463/1000000)⟩, ⟨378, false, (255739/500000)⟩, ⟨137, false, (465091/1000000)⟩, ⟨78, false, (486287/1000000)⟩, ⟨37, false, (499973/1000000)⟩, ⟨468, true, (116837/1000000)⟩, ⟨134, false, (173809/250000)⟩, ⟨13, true, (21567/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [67, 16, 100, 27, 45, 84], ⟨157, true, (54259/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [68, 17, 101, 28, 100, 11], ⟨578, true, (48027/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [69, 18, 102, 29, 50, 83], ⟨579, true, (4851/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [70, 19, 103, 30, 101, 44, 75], ⟨179, true, (19173/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [69, 32, 101, 27, 109, 23, 97], ⟨236, true, (116847/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [70, 3, 26, 105, 72, 15], ⟨357, false, (113897/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [71, 4, 27, 106, 71], ⟨578, false, (471233/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [10, 78, 104, 36, 32, 7, 82], ⟨456, true, (17699/125000)⟩⟩]
def state8 : List Endpoint := [⟨456, true, (17699/125000)⟩, ⟨578, false, (471233/1000000)⟩, ⟨357, false, (113897/250000)⟩, ⟨236, true, (116847/1000000)⟩, ⟨179, true, (19173/200000)⟩, ⟨579, true, (4851/40000)⟩, ⟨578, true, (48027/200000)⟩, ⟨157, true, (54259/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨456, true, (17699/125000)⟩, ⟨578, false, (471233/1000000)⟩, ⟨357, false, (113897/250000)⟩, ⟨236, true, (116847/1000000)⟩, ⟨179, true, (19173/200000)⟩, ⟨579, true, (4851/40000)⟩, ⟨157, true, (54259/500000)⟩, ⟨457, true, (117463/1000000)⟩, ⟨378, false, (255739/500000)⟩, ⟨137, false, (465091/1000000)⟩, ⟨78, false, (486287/1000000)⟩, ⟨37, false, (499973/1000000)⟩, ⟨468, true, (116837/1000000)⟩, ⟨134, false, (173809/250000)⟩, ⟨13, true, (21567/200000)⟩, ⟨123, true, (279/1000)⟩, ⟨469, true, (82339/500000)⟩, ⟨358, true, (18431/125000)⟩, ⟨39, true, (7327/40000)⟩, ⟨569, true, (311037/1000000)⟩, ⟨145, true, (76191/250000)⟩, ⟨357, true, (141761/500000)⟩, ⟨139, false, (615901/1000000)⟩, ⟨125, true, (79361/250000)⟩, ⟨235, true, (63551/200000)⟩, ⟨89, true, (313929/1000000)⟩, ⟨45, true, (16131/50000)⟩, ⟨25, true, (4929/15625)⟩, ⟨568, true, (196509/1000000)⟩, ⟨47, true, (24219/200000)⟩, ⟨46, true, (131659/1000000)⟩, ⟨36, true, (196509/1000000)⟩, ⟨79, true, (22171/200000)⟩, ⟨379, true, (75059/500000)⟩, ⟨137, true, (97173/500000)⟩, ⟨279, true, (21217/200000)⟩, ⟨139, true, (120003/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 27, 28, 33, 34, 36, 38, 39, 41, 44, 46, 47, 48, 49, 53, 60, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 82, 83, 87, 88, 89, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 103, 105, 106, 107, 108, 109, 110, 111, 113] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [48, 64, 68, 3, 27, 76, 26], ⟨56, true, (74013/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [49, 65, 69, 4, 68, 22, 8], ⟨567, true, (124177/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [46, 7, 37, 69, 70, 2, 18], ⟨467, true, (54349/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [46, 9, 37, 24, 82, 30, 81], ⟨27, true, (5693/40000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [6, 2, 63, 65, 83, 31, 0], ⟨26, true, (148479/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [7, 3, 64, 66, 67, 39], ⟨136, true, (181339/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,9, true⟩, [8, 4, 65, 67, 66, 39], ⟨369, true, (172311/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,1, true⟩, [9, 5, 66, 68, 20, 27, 63], ⟨146, false, (330201/1000000)⟩⟩]
def state9 : List Endpoint := [⟨146, false, (330201/1000000)⟩, ⟨369, true, (172311/1000000)⟩, ⟨136, true, (181339/1000000)⟩, ⟨26, true, (148479/1000000)⟩, ⟨27, true, (5693/40000)⟩, ⟨467, true, (54349/500000)⟩, ⟨567, true, (124177/1000000)⟩, ⟨56, true, (74013/200000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 5,7, true⟩, [10, 6, 67, 69, 10], ⟨567, false, (67397/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [51, 28, 2, 70, 23, 46, 82], ⟨16, true, (51261/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,9, true⟩, [52, 29, 3, 71, 52], ⟨569, false, (243839/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [53, 16, 44, 32, 26, 34, 77], ⟨127, true, (83851/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,9, true⟩, [20, 66, 70, 71, 30, 44, 37], ⟨69, true, (5029/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [54, 19, 69, 20, 43, 12, 3], ⟨67, true, (151243/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [55, 20, 70, 21, 85, 38, 29], ⟨237, true, (285261/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,2, false⟩, [4, 68, 20, 13, 42, 10, 92], ⟨27, true, (74609/500000)⟩⟩]
def state10 : List Endpoint := [⟨27, true, (74609/500000)⟩, ⟨237, true, (285261/1000000)⟩, ⟨67, true, (151243/1000000)⟩, ⟨69, true, (5029/31250)⟩, ⟨127, true, (83851/500000)⟩, ⟨569, false, (243839/500000)⟩, ⟨16, true, (51261/500000)⟩, ⟨567, false, (67397/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 0,3, false⟩, [5, 69, 21, 14, 92, 47, 34], ⟨37, true, (56781/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,1, true⟩, [6, 70, 22, 15, 79, 11, 53], ⟨137, true, (61179/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,9, true⟩, [7, 71, 23, 16, 78, 11], ⟨379, true, (35039/200000)⟩⟩, ⟨.polynomial 57, [3, 94, 86], ⟨25, true, (167609/500000)⟩⟩, ⟨.polynomial 58, [49, 95, 27], ⟨45, true, (165779/500000)⟩⟩, ⟨.polynomial 59, [51, 93, 33], ⟨48, true, (42687/125000)⟩⟩, ⟨.polynomial 60, [8, 94, 76], ⟨78, true, (337243/1000000)⟩⟩, ⟨.polynomial 61, [95, 10, 75], ⟨89, true, (21683/62500)⟩⟩]
def state11 : List Endpoint := [⟨89, true, (21683/62500)⟩, ⟨78, true, (337243/1000000)⟩, ⟨48, true, (42687/125000)⟩, ⟨45, true, (165779/500000)⟩, ⟨25, true, (167609/500000)⟩, ⟨379, true, (35039/200000)⟩, ⟨137, true, (61179/250000)⟩, ⟨37, true, (56781/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 62, [27, 92, 88], ⟨234, true, (302847/1000000)⟩⟩, ⟨.polynomial 63, [92, 13, 31], ⟨125, true, (18461/50000)⟩⟩, ⟨.polynomial 64, [90, 85, 23], ⟨347, true, (147349/500000)⟩⟩, ⟨.polynomial 65, [88, 86, 25], ⟨357, true, (310177/1000000)⟩⟩, ⟨.polynomial 3, [70, 0, 33], ⟨379, false, (321537/1000000)⟩⟩, ⟨.polynomial 3, [71, 1, 10], ⟨579, false, (267617/1000000)⟩⟩, ⟨.polynomial 66, [88, 23, 82], ⟨389, true, (358311/1000000)⟩⟩, ⟨.polynomial 67, [38, 87, 37], ⟨145, true, (318981/1000000)⟩⟩]
def state12 : List Endpoint := [⟨145, true, (318981/1000000)⟩, ⟨389, true, (358311/1000000)⟩, ⟨579, false, (267617/1000000)⟩, ⟨379, false, (321537/1000000)⟩, ⟨357, true, (310177/1000000)⟩, ⟨347, true, (147349/500000)⟩, ⟨125, true, (18461/50000)⟩, ⟨234, true, (302847/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨145, true, (318981/1000000)⟩, ⟨389, true, (358311/1000000)⟩, ⟨579, false, (267617/1000000)⟩, ⟨379, false, (321537/1000000)⟩, ⟨357, true, (310177/1000000)⟩, ⟨347, true, (147349/500000)⟩, ⟨125, true, (18461/50000)⟩, ⟨234, true, (302847/1000000)⟩, ⟨89, true, (21683/62500)⟩, ⟨78, true, (337243/1000000)⟩, ⟨48, true, (42687/125000)⟩, ⟨45, true, (165779/500000)⟩, ⟨25, true, (167609/500000)⟩, ⟨379, true, (35039/200000)⟩, ⟨137, true, (61179/250000)⟩, ⟨37, true, (56781/200000)⟩, ⟨237, true, (285261/1000000)⟩, ⟨67, true, (151243/1000000)⟩, ⟨569, false, (243839/500000)⟩, ⟨567, false, (67397/250000)⟩, ⟨146, false, (330201/1000000)⟩, ⟨567, true, (124177/1000000)⟩, ⟨456, true, (17699/125000)⟩, ⟨578, false, (471233/1000000)⟩, ⟨357, false, (113897/250000)⟩, ⟨179, true, (19173/200000)⟩, ⟨579, true, (4851/40000)⟩, ⟨137, false, (465091/1000000)⟩, ⟨78, false, (486287/1000000)⟩, ⟨37, false, (499973/1000000)⟩, ⟨468, true, (116837/1000000)⟩, ⟨134, false, (173809/250000)⟩, ⟨123, true, (279/1000)⟩, ⟨358, true, (18431/125000)⟩, ⟨39, true, (7327/40000)⟩, ⟨139, false, (615901/1000000)⟩, ⟨568, true, (196509/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 21, 23, 24, 30, 32, 33, 34, 36, 37, 41, 42, 43, 44, 45, 47, 49, 50, 54, 60, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 110, 111] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 68, [21, 26, 52], ⟨569, true, (84613/250000)⟩⟩, ⟨.polynomial 8, [73, 58, 16, 60, 25], ⟨36, true, (199621/1000000)⟩⟩, ⟨.polynomial 69, [9, 62, 34, 64, 33], ⟨235, true, (351871/1000000)⟩⟩, ⟨.polynomial 70, [0, 60, 19, 62, 27], ⟨236, true, (65029/500000)⟩⟩, ⟨.polynomial 71, [64, 61, 63, 18, 28], ⟨136, true, (191621/1000000)⟩⟩, ⟨.polynomial 10, [64, 18, 63, 62, 29], ⟨369, true, (17743/100000)⟩⟩, ⟨.polynomial 11, [43, 10, 77, 66, 55], ⟨157, true, (111797/1000000)⟩⟩, ⟨.polynomial 12, [79, 61, 44, 65, 49], ⟨59, true, (159019/1000000)⟩⟩]
def state13 : List Endpoint := [⟨59, true, (159019/1000000)⟩, ⟨157, true, (111797/1000000)⟩, ⟨369, true, (17743/100000)⟩, ⟨136, true, (191621/1000000)⟩, ⟨236, true, (65029/500000)⟩, ⟨235, true, (351871/1000000)⟩, ⟨36, true, (199621/1000000)⟩, ⟨569, true, (84613/250000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 14, [79, 66, 0, 12, 57], ⟨579, true, (12991/100000)⟩⟩, ⟨.polynomial 14, [58, 11, 80, 67, 13], ⟨59, false, (137037/250000)⟩⟩, ⟨.polynomial 72, [70, 66, 43, 10, 49], ⟨345, true, (132933/1000000)⟩⟩, ⟨.polynomial 73, [84, 71, 48, 43, 56], ⟨13, true, (56371/500000)⟩⟩, ⟨.polynomial 16, [0, 66, 81, 72, 47], ⟨15, true, (15227/125000)⟩⟩, ⟨.polynomial 74, [72, 66, 70, 49, 32], ⟨368, true, (3121/31250)⟩⟩, ⟨.polynomial 75, [43, 16, 85, 27, 18], ⟨79, false, (378843/1000000)⟩⟩, ⟨.polynomial 18, [20, 8, 19, 70, 42], ⟨457, true, (132861/1000000)⟩⟩]
def state14 : List Endpoint := [⟨457, true, (132861/1000000)⟩, ⟨79, false, (378843/1000000)⟩, ⟨368, true, (3121/31250)⟩, ⟨15, true, (15227/125000)⟩, ⟨13, true, (56371/500000)⟩, ⟨345, true, (132933/1000000)⟩, ⟨59, false, (137037/250000)⟩, ⟨579, true, (12991/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 20, [50, 70, 85, 74, 6], ⟨139, true, (148823/1000000)⟩⟩, ⟨.polynomial 76, [75, 69, 11, 8, 35], ⟨379, true, (17961/100000)⟩⟩, ⟨.polynomial 77, [1, 68, 19, 43, 21], ⟨189, true, (149873/1000000)⟩⟩, ⟨.polynomial 27, [91, 82, 77, 92, 11, 51, 64], ⟨39, true, (206653/1000000)⟩⟩, ⟨.polynomial 78, [79, 83, 19, 52, 14, 26, 61], ⟨126, true, (223891/1000000)⟩⟩, ⟨.polynomial 79, [25, 84, 12, 53, 3, 27, 62], ⟨127, true, (174513/1000000)⟩⟩, ⟨.polynomial 80, [88, 81, 1, 11, 87, 82, 68], ⟨146, true, (177659/1000000)⟩⟩, ⟨.polynomial 81, [34, 9, 79, 21, 33, 82, 71], ⟨346, true, (47597/500000)⟩⟩]
def state15 : List Endpoint := [⟨346, true, (47597/500000)⟩, ⟨146, true, (177659/1000000)⟩, ⟨127, true, (174513/1000000)⟩, ⟨126, true, (223891/1000000)⟩, ⟨39, true, (206653/1000000)⟩, ⟨189, true, (149873/1000000)⟩, ⟨379, true, (17961/100000)⟩, ⟨139, true, (148823/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 29, [95, 10, 33, 83, 94, 81, 47], ⟨36, true, (22323/100000)⟩⟩, ⟨.polynomial 82, [12, 7, 79, 40, 94, 29, 52], ⟨59, true, (41459/250000)⟩⟩, ⟨.polynomial 83, [85, 81, 83, 26, 30, 3, 57], ⟨567, true, (134371/1000000)⟩⟩, ⟨.polynomial 31, [101, 49, 99, 92, 39, 3, 73], ⟨46, true, (145581/1000000)⟩⟩, ⟨.polynomial 84, [88, 93, 34, 4, 60, 50, 48], ⟨235, true, (210771/500000)⟩⟩, ⟨.polynomial 84, [89, 94, 35, 5, 61, 51, 75], ⟨146, true, (36971/200000)⟩⟩, ⟨.polynomial 32, [102, 85, 17, 35, 18, 14, 72], ⟨47, true, (131683/1000000)⟩⟩, ⟨.polynomial 85, [2, 56, 37, 13, 63, 22, 73], ⟨279, true, (163117/1000000)⟩⟩]
def state16 : List Endpoint := [⟨279, true, (163117/1000000)⟩, ⟨47, true, (131683/1000000)⟩, ⟨146, true, (36971/200000)⟩, ⟨235, true, (210771/500000)⟩, ⟨46, true, (145581/1000000)⟩, ⟨567, true, (134371/1000000)⟩, ⟨59, true, (41459/250000)⟩, ⟨36, true, (22323/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨279, true, (163117/1000000)⟩, ⟨47, true, (131683/1000000)⟩, ⟨146, true, (36971/200000)⟩, ⟨46, true, (145581/1000000)⟩, ⟨567, true, (134371/1000000)⟩, ⟨59, true, (41459/250000)⟩, ⟨36, true, (22323/100000)⟩, ⟨346, true, (47597/500000)⟩, ⟨127, true, (174513/1000000)⟩, ⟨39, true, (206653/1000000)⟩, ⟨189, true, (149873/1000000)⟩, ⟨379, true, (17961/100000)⟩, ⟨139, true, (148823/1000000)⟩, ⟨457, true, (132861/1000000)⟩, ⟨79, false, (378843/1000000)⟩, ⟨368, true, (3121/31250)⟩, ⟨15, true, (15227/125000)⟩, ⟨345, true, (132933/1000000)⟩, ⟨579, true, (12991/100000)⟩, ⟨157, true, (111797/1000000)⟩, ⟨369, true, (17743/100000)⟩, ⟨136, true, (191621/1000000)⟩, ⟨236, true, (65029/500000)⟩, ⟨389, true, (358311/1000000)⟩, ⟨357, true, (310177/1000000)⟩, ⟨89, true, (21683/62500)⟩, ⟨78, true, (337243/1000000)⟩, ⟨25, true, (167609/500000)⟩, ⟨137, true, (61179/250000)⟩, ⟨237, true, (285261/1000000)⟩, ⟨67, true, (151243/1000000)⟩, ⟨78, false, (486287/1000000)⟩, ⟨468, true, (116837/1000000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨359, false, (189/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 25, 26, 27, 28, 33, 36, 40, 41, 44, 46, 48, 49, 60, 62, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 35, [64, 44, 24, 25, 63, 23, 33], ⟨37, true, (58047/200000)⟩⟩, ⟨.polynomial 86, [44, 64, 25], ⟨37, false, (236659/500000)⟩⟩, ⟨.polynomial 87, [0, 16, 13], ⟨39, false, (672551/1000000)⟩⟩, ⟨.polynomial 37, [4, 66, 16], ⟨45, true, (44693/125000)⟩⟩, ⟨.polynomial 38, [7, 64, 36], ⟨48, true, (177709/500000)⟩⟩, ⟨.polynomial 39, [68, 35, 9], ⟨56, true, (189307/500000)⟩⟩, ⟨.polynomial 88, [28, 64, 13], ⟨234, true, (79563/250000)⟩⟩, ⟨.polynomial 44, [64, 15, 26], ⟨125, true, (37931/100000)⟩⟩]
def state17 : List Endpoint := [⟨125, true, (37931/100000)⟩, ⟨234, true, (79563/250000)⟩, ⟨56, true, (189307/500000)⟩, ⟨48, true, (177709/500000)⟩, ⟨45, true, (44693/125000)⟩, ⟨39, false, (672551/1000000)⟩, ⟨37, false, (236659/500000)⟩, ⟨37, true, (58047/200000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 89, [15, 29, 10], ⟨134, true, (47167/100000)⟩⟩, ⟨.polynomial 46, [62, 60, 13], ⟨357, true, (320371/1000000)⟩⟩, ⟨.polynomial 90, [63, 46, 30], ⟨569, false, (482559/1000000)⟩⟩, ⟨.polynomial 47, [47, 22, 29], ⟨357, false, (443469/1000000)⟩⟩, ⟨.polynomial 91, [63, 27, 59], ⟨378, true, (17867/62500)⟩⟩, ⟨.polynomial 48, [26, 62, 32], ⟨145, true, (168829/500000)⟩⟩, ⟨.polynomial 49, [18, 32, 60], ⟨569, true, (357281/1000000)⟩⟩, ⟨.polynomial 50, [2, 46], ⟨38, true, (149981/1000000)⟩⟩]
def state18 : List Endpoint := [⟨38, true, (149981/1000000)⟩, ⟨569, true, (357281/1000000)⟩, ⟨145, true, (168829/500000)⟩, ⟨378, true, (17867/62500)⟩, ⟨357, false, (443469/1000000)⟩, ⟨569, false, (482559/1000000)⟩, ⟨357, true, (320371/1000000)⟩, ⟨134, true, (47167/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 92, [10, 5], ⟨69, true, (100009/500000)⟩⟩, ⟨.polynomial 52, [4, 5], ⟨358, true, (80973/500000)⟩⟩, ⟨.polynomial 53, [3, 53], ⟨469, true, (94581/500000)⟩⟩, ⟨.polynomial 54, [12], ⟨123, true, (79563/250000)⟩⟩, ⟨.polynomial 55, [36], ⟨13, true, (15227/125000)⟩⟩, ⟨.polynomial 56, [7], ⟨134, false, (331171/500000)⟩⟩, ⟨.polynomial 56, [13], ⟨145, false, (52833/100000)⟩⟩, ⟨.polynomial 93, [40], ⟨135, false, (867067/1000000)⟩⟩]
def state19 : List Endpoint := [⟨135, false, (867067/1000000)⟩, ⟨145, false, (52833/100000)⟩, ⟨134, false, (331171/500000)⟩, ⟨13, true, (15227/125000)⟩, ⟨123, true, (79563/250000)⟩, ⟨469, true, (94581/500000)⟩, ⟨358, true, (80973/500000)⟩, ⟨69, true, (100009/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [67, 77, 18, 30, 19, 79, 74], ⟨468, true, (120843/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [68, 15, 88, 24, 68], ⟨37, false, (115781/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [69, 16, 89, 25, 10, 68], ⟨78, false, (44721/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [70, 17, 90, 26, 6, 3], ⟨137, false, (413617/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,5, false⟩, [71, 18, 91, 27, 24, 45], ⟨457, true, (18099/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [72, 19, 92, 28, 45, 83], ⟨157, true, (59081/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [73, 20, 93, 29, 92, 12], ⟨578, true, (5417/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [74, 21, 94, 30, 36, 83], ⟨579, true, (134251/1000000)⟩⟩]
def state20 : List Endpoint := [⟨579, true, (134251/1000000)⟩, ⟨578, true, (5417/20000)⟩, ⟨157, true, (59081/500000)⟩, ⟨457, true, (18099/125000)⟩, ⟨137, false, (413617/1000000)⟩, ⟨78, false, (44721/100000)⟩, ⟨37, false, (115781/250000)⟩, ⟨468, true, (120843/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [74, 1, 58, 95, 75, 14], ⟨357, false, (107267/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [75, 2, 59, 96, 94, 81, 43], ⟨179, true, (49517/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [7, 81, 94, 64, 100, 63, 93], ⟨236, true, (132981/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,5, false⟩, [8, 82, 95, 65, 62, 92, 73], ⟨256, false, (50149/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [9, 83, 96, 66, 32, 7, 86], ⟨456, true, (158783/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [78, 44, 95, 2, 64, 101, 33], ⟨56, true, (6098/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [79, 45, 96, 3, 30, 92, 24], ⟨156, true, (196939/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [80, 46, 97, 4, 96, 29, 10], ⟨567, true, (67737/500000)⟩⟩]
def state21 : List Endpoint := [⟨567, true, (67737/500000)⟩, ⟨156, true, (196939/500000)⟩, ⟨56, true, (6098/15625)⟩, ⟨456, true, (158783/1000000)⟩, ⟨256, false, (50149/125000)⟩, ⟨236, true, (132981/1000000)⟩, ⟨179, true, (49517/500000)⟩, ⟨357, false, (107267/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨567, true, (67737/500000)⟩, ⟨156, true, (196939/500000)⟩, ⟨56, true, (6098/15625)⟩, ⟨456, true, (158783/1000000)⟩, ⟨256, false, (50149/125000)⟩, ⟨236, true, (132981/1000000)⟩, ⟨179, true, (49517/500000)⟩, ⟨357, false, (107267/250000)⟩, ⟨579, true, (134251/1000000)⟩, ⟨157, true, (59081/500000)⟩, ⟨457, true, (18099/125000)⟩, ⟨137, false, (413617/1000000)⟩, ⟨37, false, (115781/250000)⟩, ⟨468, true, (120843/1000000)⟩, ⟨135, false, (867067/1000000)⟩, ⟨145, false, (52833/100000)⟩, ⟨134, false, (331171/500000)⟩, ⟨13, true, (15227/125000)⟩, ⟨123, true, (79563/250000)⟩, ⟨469, true, (94581/500000)⟩, ⟨358, true, (80973/500000)⟩, ⟨69, true, (100009/500000)⟩, ⟨38, true, (149981/1000000)⟩, ⟨569, true, (357281/1000000)⟩, ⟨145, true, (168829/500000)⟩, ⟨357, true, (320371/1000000)⟩, ⟨125, true, (37931/100000)⟩, ⟨39, false, (672551/1000000)⟩, ⟨279, true, (163117/1000000)⟩, ⟨146, true, (36971/200000)⟩, ⟨46, true, (145581/1000000)⟩, ⟨59, true, (41459/250000)⟩, ⟨36, true, (22323/100000)⟩, ⟨346, true, (47597/500000)⟩, ⟨127, true, (174513/1000000)⟩, ⟨39, true, (206653/1000000)⟩, ⟨379, true, (17961/100000)⟩, ⟨139, true, (148823/1000000)⟩, ⟨15, true, (15227/125000)⟩, ⟨25, true, (167609/500000)⟩, ⟨137, true, (61179/250000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨359, false, (189/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 30, 32, 37, 40, 42, 43, 45, 46, 47, 48, 49, 51, 52, 56, 67, 68, 74, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 100, 101, 103, 104, 105, 106] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [47, 33, 62, 5, 34, 40, 54], ⟨167, true, (25227/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [44, 9, 29, 62, 63, 4, 20], ⟨467, true, (119127/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [16, 11, 42, 27, 70, 41, 69], ⟨27, true, (80681/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [10, 3, 59, 61, 71, 42, 0], ⟨26, true, (160317/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,7, false⟩, [11, 4, 60, 62, 16, 69], ⟨67, false, (60551/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [12, 5, 61, 63, 64, 45], ⟨136, true, (40693/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,9, true⟩, [13, 6, 62, 64, 63, 42], ⟨369, true, (189353/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,1, true⟩, [14, 7, 63, 65, 23, 31, 61], ⟨146, false, (140937/500000)⟩⟩]
def state22 : List Endpoint := [⟨146, false, (140937/500000)⟩, ⟨369, true, (189353/1000000)⟩, ⟨136, true, (40693/200000)⟩, ⟨67, false, (60551/250000)⟩, ⟨26, true, (160317/1000000)⟩, ⟨27, true, (80681/500000)⟩, ⟨467, true, (119127/1000000)⟩, ⟨167, true, (25227/200000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [50, 31, 1, 66, 25, 46, 72], ⟨16, true, (113919/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,1, true⟩, [51, 32, 2, 67, 27, 35, 69], ⟨126, true, (67969/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,1, true⟩, [52, 33, 3, 68, 24, 63], ⟨156, false, (530451/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,9, true⟩, [53, 34, 4, 69, 53], ⟨569, false, (117659/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [54, 20, 48, 37, 29, 50, 76], ⟨17, true, (105011/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [55, 21, 49, 38, 31, 39, 73], ⟨127, true, (201453/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [29, 23, 68, 24, 44, 16, 5], ⟨67, true, (33929/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [4, 14, 15, 24, 54, 82, 11], ⟨27, true, (165591/1000000)⟩⟩]
def state23 : List Endpoint := [⟨27, true, (165591/1000000)⟩, ⟨67, true, (33929/200000)⟩, ⟨127, true, (201453/1000000)⟩, ⟨17, true, (105011/1000000)⟩, ⟨569, false, (117659/250000)⟩, ⟨156, false, (530451/1000000)⟩, ⟨126, true, (67969/250000)⟩, ⟨16, true, (113919/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 0,3, false⟩, [4, 67, 24, 16, 82, 48, 51], ⟨37, true, (307683/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,1, true⟩, [5, 68, 25, 17, 76, 11, 54], ⟨137, true, (272139/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,9, true⟩, [6, 69, 26, 18, 75, 11], ⟨379, true, (191151/1000000)⟩⟩, ⟨.polynomial 57, [3, 84, 80], ⟨25, true, (351591/1000000)⟩⟩, ⟨.polynomial 0, [3, 85, 45], ⟨35, true, (360527/500000)⟩⟩, ⟨.polynomial 59, [51, 84, 34], ⟨48, true, (5616/15625)⟩⟩, ⟨.polynomial 60, [7, 85, 74], ⟨78, true, (71129/200000)⟩⟩, ⟨.polynomial 61, [86, 44, 73], ⟨89, true, (193009/500000)⟩⟩]
def state24 : List Endpoint := [⟨89, true, (193009/500000)⟩, ⟨78, true, (71129/200000)⟩, ⟨48, true, (5616/15625)⟩, ⟨35, true, (360527/500000)⟩, ⟨25, true, (351591/1000000)⟩, ⟨379, true, (191151/1000000)⟩, ⟨137, true, (272139/1000000)⟩, ⟨37, true, (307683/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨89, true, (193009/500000)⟩, ⟨78, true, (71129/200000)⟩, ⟨48, true, (5616/15625)⟩, ⟨35, true, (360527/500000)⟩, ⟨25, true, (351591/1000000)⟩, ⟨379, true, (191151/1000000)⟩, ⟨137, true, (272139/1000000)⟩, ⟨127, true, (201453/1000000)⟩, ⟨17, true, (105011/1000000)⟩, ⟨569, false, (117659/250000)⟩, ⟨126, true, (67969/250000)⟩, ⟨146, false, (140937/500000)⟩, ⟨136, true, (40693/200000)⟩, ⟨67, false, (60551/250000)⟩, ⟨467, true, (119127/1000000)⟩, ⟨567, true, (67737/500000)⟩, ⟨156, true, (196939/500000)⟩, ⟨456, true, (158783/1000000)⟩, ⟨256, false, (50149/125000)⟩, ⟨179, true, (49517/500000)⟩, ⟨579, true, (134251/1000000)⟩, ⟨157, true, (59081/500000)⟩, ⟨457, true, (18099/125000)⟩, ⟨137, false, (413617/1000000)⟩, ⟨37, false, (115781/250000)⟩, ⟨135, false, (867067/1000000)⟩, ⟨134, false, (331171/500000)⟩, ⟨13, true, (15227/125000)⟩, ⟨123, true, (79563/250000)⟩, ⟨358, true, (80973/500000)⟩, ⟨38, true, (149981/1000000)⟩, ⟨357, true, (320371/1000000)⟩, ⟨39, false, (672551/1000000)⟩, ⟨279, true, (163117/1000000)⟩, ⟨146, true, (36971/200000)⟩, ⟨59, true, (41459/250000)⟩, ⟨346, true, (47597/500000)⟩, ⟨139, true, (148823/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨359, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 14, 16, 18, 19, 22, 24, 25, 27, 28, 30, 32, 33, 34, 35, 36, 38, 40, 41, 42, 44, 46, 49, 51, 52, 53, 55, 57, 61, 65, 66, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 85, 86, 87, 88, 89, 91] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 63, [54, 7, 21], ⟨125, true, (82523/200000)⟩⟩, ⟨.polynomial 94, [55, 34, 21], ⟨259, true, (12199/31250)⟩⟩, ⟨.polynomial 95, [38, 14, 36], ⟨134, true, (241757/500000)⟩⟩, ⟨.polynomial 64, [39, 54, 17], ⟨347, true, (307321/1000000)⟩⟩, ⟨.polynomial 2, [35, 10, 25], ⟨135, true, (44417/62500)⟩⟩, ⟨.polynomial 65, [58, 56, 20], ⟨357, true, (160737/500000)⟩⟩, ⟨.polynomial 3, [45, 11, 26], ⟨357, false, (427587/1000000)⟩⟩, ⟨.polynomial 3, [46, 1, 27], ⟨379, false, (18579/62500)⟩⟩]
def state25 : List Endpoint := [⟨379, false, (18579/62500)⟩, ⟨357, false, (427587/1000000)⟩, ⟨357, true, (160737/500000)⟩, ⟨135, true, (44417/62500)⟩, ⟨347, true, (307321/1000000)⟩, ⟨134, true, (241757/500000)⟩, ⟨259, true, (12199/31250)⟩, ⟨125, true, (82523/200000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 3, [47, 2, 13], ⟨579, false, (60091/250000)⟩⟩, ⟨.polynomial 67, [31, 58, 30], ⟨145, true, (177977/500000)⟩⟩, ⟨.polynomial 96, [13, 67, 37, 45, 42], ⟨15, true, (8109/62500)⟩⟩, ⟨.polynomial 5, [14, 12, 41, 69, 54], ⟨37, true, (308487/1000000)⟩⟩, ⟨.polynomial 7, [15, 49, 39, 64, 37], ⟨39, true, (110631/500000)⟩⟩, ⟨.polynomial 8, [16, 64, 1, 66, 6], ⟨36, true, (55981/250000)⟩⟩, ⟨.polynomial 71, [9, 65, 67, 20, 7], ⟨136, true, (668/3125)⟩⟩, ⟨.polynomial 97, [54, 38, 10, 20, 9], ⟨139, false, (136561/250000)⟩⟩]
def state26 : List Endpoint := [⟨139, false, (136561/250000)⟩, ⟨136, true, (668/3125)⟩, ⟨36, true, (55981/250000)⟩, ⟨39, true, (110631/500000)⟩, ⟨37, true, (308487/1000000)⟩, ⟨15, true, (8109/62500)⟩, ⟨145, true, (177977/500000)⟩, ⟨579, false, (60091/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 10, [69, 21, 68, 67, 9], ⟨369, true, (192519/1000000)⟩⟩, ⟨.polynomial 14, [61, 8, 75, 69, 11], ⟨59, false, (22729/50000)⟩⟩, ⟨.polynomial 72, [13, 68, 47, 8, 56], ⟨345, true, (4607/31250)⟩⟩, ⟨.polynomial 73, [78, 14, 8, 47, 60], ⟨13, true, (127939/1000000)⟩⟩, ⟨.polynomial 16, [0, 68, 77, 15, 4], ⟨15, true, (17847/125000)⟩⟩, ⟨.polynomial 98, [7, 68, 77, 72, 34], ⟨368, true, (12169/100000)⟩⟩, ⟨.polynomial 99, [77, 38, 32, 39, 33], ⟨256, true, (56621/200000)⟩⟩, ⟨.polynomial 99, [78, 39, 33, 40, 41], ⟨146, true, (198907/1000000)⟩⟩]
def state27 : List Endpoint := [⟨146, true, (198907/1000000)⟩, ⟨256, true, (56621/200000)⟩, ⟨368, true, (12169/100000)⟩, ⟨15, true, (17847/125000)⟩, ⟨13, true, (127939/1000000)⟩, ⟨345, true, (4607/31250)⟩, ⟨59, false, (22729/50000)⟩, ⟨369, true, (192519/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨146, true, (198907/1000000)⟩, ⟨256, true, (56621/200000)⟩, ⟨368, true, (12169/100000)⟩, ⟨15, true, (17847/125000)⟩, ⟨345, true, (4607/31250)⟩, ⟨59, false, (22729/50000)⟩, ⟨369, true, (192519/1000000)⟩, ⟨136, true, (668/3125)⟩, ⟨36, true, (55981/250000)⟩, ⟨39, true, (110631/500000)⟩, ⟨145, true, (177977/500000)⟩, ⟨379, false, (18579/62500)⟩, ⟨357, true, (160737/500000)⟩, ⟨135, true, (44417/62500)⟩, ⟨347, true, (307321/1000000)⟩, ⟨134, true, (241757/500000)⟩, ⟨259, true, (12199/31250)⟩, ⟨125, true, (82523/200000)⟩, ⟨89, true, (193009/500000)⟩, ⟨48, true, (5616/15625)⟩, ⟨35, true, (360527/500000)⟩, ⟨25, true, (351591/1000000)⟩, ⟨137, true, (272139/1000000)⟩, ⟨17, true, (105011/1000000)⟩, ⟨569, false, (117659/250000)⟩, ⟨456, true, (158783/1000000)⟩, ⟨179, true, (49517/500000)⟩, ⟨137, false, (413617/1000000)⟩, ⟨37, false, (115781/250000)⟩, ⟨134, false, (331171/500000)⟩, ⟨123, true, (79563/250000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 14, 16, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 30, 32, 33, 41, 43, 47, 48, 50, 52, 64, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 100, [46, 22, 23, 12, 28], ⟨157, true, (6377/50000)⟩⟩, ⟨.polynomial 18, [15, 0, 13, 39, 28], ⟨457, true, (33409/200000)⟩⟩, ⟨.polynomial 20, [11, 39, 47, 43, 7], ⟨139, true, (11703/62500)⟩⟩, ⟨.polynomial 101, [0, 39, 9, 29, 14], ⟨169, true, (122719/1000000)⟩⟩, ⟨.polynomial 23, [19, 50, 42, 24, 18, 7, 31], ⟨45, true, (15077/40000)⟩⟩, ⟨.polynomial 102, [49, 21, 40, 26, 23, 6, 36], ⟨69, true, (106207/500000)⟩⟩, ⟨.polynomial 81, [1, 8, 45, 14, 25, 48, 39], ⟨346, true, (114227/1000000)⟩⟩, ⟨.polynomial 83, [49, 45, 47, 17, 19, 7, 36], ⟨567, true, (159579/1000000)⟩⟩]
def state28 : List Endpoint := [⟨567, true, (159579/1000000)⟩, ⟨346, true, (114227/1000000)⟩, ⟨69, true, (106207/500000)⟩, ⟨45, true, (15077/40000)⟩, ⟨169, true, (122719/1000000)⟩, ⟨139, true, (11703/62500)⟩, ⟨457, true, (33409/200000)⟩, ⟨157, true, (6377/50000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 84, [21, 51, 25, 1, 38, 33, 40], ⟨146, true, (54369/250000)⟩⟩, ⟨.polynomial 103, [29, 45, 21, 3, 55, 15, 33], ⟨37, true, (162809/500000)⟩⟩, ⟨.polynomial 104, [23, 46, 9, 16, 22, 6, 34], ⟨137, true, (69107/250000)⟩⟩, ⟨.polynomial 89, [4, 18, 2], ⟨134, true, (545463/1000000)⟩⟩, ⟨.polynomial 105, [24, 1, 11], ⟨135, true, (362721/500000)⟩⟩, ⟨.polynomial 46, [55, 53, 5], ⟨357, true, (345579/1000000)⟩⟩, ⟨.polynomial 48, [12, 52, 13], ⟨145, true, (77517/200000)⟩⟩, ⟨.polynomial 56, [0], ⟨134, false, (122483/200000)⟩⟩]
def state29 : List Endpoint := [⟨134, false, (122483/200000)⟩, ⟨145, true, (77517/200000)⟩, ⟨357, true, (345579/1000000)⟩, ⟨135, true, (362721/500000)⟩, ⟨134, true, (545463/1000000)⟩, ⟨137, true, (69107/250000)⟩, ⟨37, true, (162809/500000)⟩, ⟨146, true, (54369/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨134, false, (122483/200000)⟩, ⟨145, true, (77517/200000)⟩, ⟨357, true, (345579/1000000)⟩, ⟨135, true, (362721/500000)⟩, ⟨134, true, (545463/1000000)⟩, ⟨137, true, (69107/250000)⟩, ⟨37, true, (162809/500000)⟩, ⟨146, true, (54369/250000)⟩, ⟨346, true, (114227/1000000)⟩, ⟨15, true, (17847/125000)⟩, ⟨345, true, (4607/31250)⟩, ⟨136, true, (668/3125)⟩, ⟨35, false, (220/251)⟩, ⟨147, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 9, 19, 20, 23, 50, 54, 56, 58, 62] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 56, [4], ⟨145, false, (454537/1000000)⟩⟩, ⟨.polynomial 93, [11], ⟨135, false, (26643/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [14, 4, 18, 8, 11, 5], ⟨157, true, (26653/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [3, 10, 14, 11, 3], ⟨136, false, (35089/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [2, 1, 9, 6, 14, 5], ⟨457, true, (36029/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [4, 2, 18, 0, 13, 20, 1], ⟨367, false, (44229/500000)⟩⟩]
def state30 : List Endpoint := [⟨367, false, (44229/500000)⟩, ⟨457, true, (36029/200000)⟩, ⟨136, false, (35089/125000)⟩, ⟨157, true, (26653/200000)⟩, ⟨135, false, (26643/31250)⟩, ⟨145, false, (454537/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : False := by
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
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  exact false_of_endpoints (index := areaIndex (3,6,7))
    (l := 20) (u := 0) (low := (93/1000)) (high := (44229/500000))
    hstate30 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : False := by
  have hbox := BoundsRpmmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmmmmpp
