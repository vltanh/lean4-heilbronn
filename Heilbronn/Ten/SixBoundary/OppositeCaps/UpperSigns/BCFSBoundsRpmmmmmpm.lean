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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmmm

/-! The scalar contradiction of the BC/FS route BoundsRpmmmmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmmmmpm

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

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (7,8,1) false, Bracket.fact (5,6,2) false, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (7,8,5) true, Bracket.fact (6,2,1) false, Bracket.fact (6,9,4) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (6,0,9) false, Bracket.fact (6,0,4) false, Bracket.fact (2,6,8) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (3,6,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (3,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-235335265021/6902500000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((284651559993/5500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,8) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((130678163/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((7274638426979/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((41824571879/1568750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  let tb13 := (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (6,0,4) false) :: (Bracket.fact (2,6,8) false) :: tb5
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .central false, .hull 4, .hull 5, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨4, .central false, .hull 2, .hull 4, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩]) ht5 (by rfl)
  let tb18 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (7,8,5) true) :: tb13
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht13 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    have hp : InTriangle (W 6) (W 3) (W 9) (W 1) := ⟨Bracket.read_sound (b := (3,9,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (9,1,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (1,3,6)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 3) (W 9) (W 1) := by
      intro hq
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,3,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (9,3,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (28679537397/55000000000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨125, false, (52463386039/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (10537613961/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (28679537397/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((28679537397/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (52706729033/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((52706729033/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52463386039/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52463386039/63001000000))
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
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (2,4,5) true (10537613961/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-10537613961/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,5,7⟩
def clause : Clause := [[(-1,[234, 257]), (1,[235, 247]), (-1,[237, 245])]]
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
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 5 2 3 1 7
def clause : Clause := [[(-1,[123, 57]), (-1,[137, 25]), (1,[127, 35]), (-1,[237, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 8 3 5 6 9
def clause : Clause := [[(1,[356, 89]), (-1,[569, 38]), (-1,[369, 58]), (-1,[359, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 4 3 5 1 9
def clause : Clause := [[(1,[135, 249]), (-1,[159, 234]), (-1,[139, 245]), (-1,[359, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 6 0 4 5 8
def clause : Clause := [[(-1,[45, 268]), (-1,[458, 26]), (-1,[58, 246]), (1,[48, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 7 0 5 6 8
def clause : Clause := [[(-1,[56, 378]), (1,[568, 37]), (-1,[68, 357]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 5 8 0 4 1 7
def clause : Clause := [[(-1,[14, 578]), (-1,[147, 58]), (-1,[17, 458]), (1,[47, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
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
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [[(1,[25, 18]), (-1,[12, 58]), (-1,[28, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (1,[126, 35]), (-1,[236, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(1,[356, 78]), (-1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (-1,[135, 246]), (1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 3 1 0 2 5 7
def clause : Clause := [[(-1,[25, 137]), (-1,[257, 13]), (-1,[57, 123]), (1,[27, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [[(-1,[25, 468]), (1,[258, 46]), (-1,[58, 246]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 1 9 0 3 5 6
def clause : Clause := [[(1,[35, 169]), (-1,[356, 19]), (-1,[56, 139]), (-1,[36, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨5,2,4,1,8⟩
def clause : Clause := [[(1,[245, 158]), (-1,[125, 458]), (-1,[258, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨1,0,2,3,9⟩
def clause : Clause := [[(-1,[12, 139]), (1,[13, 129]), (-1,[19, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨0,3,5,1,8⟩
def clause : Clause := [[(1,[35, 18]), (-1,[13, 58]), (-1,[38, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 3 6 0 4 7 8
def clause : Clause := [[(-1,[47, 368]), (-1,[478, 36]), (1,[78, 346]), (-1,[48, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (1,[135, 279]), (-1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (-1,[569, 123]), (1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    signed_clause hs C30.terms (by simpa [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C31.terms (by simpa [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C32.terms (by
      have h := p.upper_area.1
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C33.terms (by
      have h := p.upper_area.2
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 59, 36], ⟨37, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [70, 62, 68, 66, 15], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [71, 60, 70, 66, 15], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [68, 57, 67, 63, 14], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [57, 48, 54, 52, 12], ⟨247, true, (6027/62500)⟩⟩, ⟨.polynomial 5, [74, 42, 3, 57, 18], ⟨123, true, (107401/1000000)⟩⟩, ⟨.polynomial 6, [75, 41, 71, 55, 14], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 7, [72, 51, 66, 59, 21], ⟨357, true, (131143/1000000)⟩⟩]
def state0 : List Endpoint := [⟨357, true, (131143/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨123, true, (107401/1000000)⟩, ⟨247, true, (6027/62500)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨37, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [67, 51, 66, 52, 22], ⟨578, true, (131143/1000000)⟩⟩, ⟨.polynomial 9, [7, 27, 65, 46, 11], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 10, [3, 32, 68, 48, 22], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 11, [5, 70, 43, 79, 61, 1, 24], ⟨127, true, (13453/100000)⟩⟩, ⟨.polynomial 12, [29, 5, 40, 70, 46, 66, 22], ⟨356, true, (134179/1000000)⟩⟩, ⟨.polynomial 13, [31, 66, 44, 61, 47, 60, 16], ⟨249, true, (108971/500000)⟩⟩, ⟨.polynomial 14, [47, 9, 44, 61, 46, 60, 23], ⟨167, true, (112707/1000000)⟩⟩, ⟨.polynomial 15, [48, 1, 43, 62, 46, 61, 24], ⟨169, true, (12983/100000)⟩⟩]
def state1 : List Endpoint := [⟨169, true, (12983/100000)⟩, ⟨167, true, (112707/1000000)⟩, ⟨249, true, (108971/500000)⟩, ⟨356, true, (134179/1000000)⟩, ⟨127, true, (13453/100000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨578, true, (131143/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [79, 58, 38, 82, 74, 62, 28], ⟨256, true, (131659/1000000)⟩⟩, ⟨.polynomial 17, [77, 44, 71, 9, 75, 47, 16], ⟨568, true, (18589/125000)⟩⟩, ⟨.polynomial 18, [86, 39, 62, 80, 77, 65, 19], ⟨27, true, (128681/1000000)⟩⟩, ⟨.polynomial 19, [88, 43, 84, 65, 87, 58, 27], ⟨46, true, (131659/1000000)⟩⟩, ⟨.polynomial 20, [82, 11, 41, 78, 77, 42, 20], ⟨47, true, (25433/250000)⟩⟩, ⟨.polynomial 21, [2, 80, 65], ⟨25, true, (314681/1000000)⟩⟩, ⟨.polynomial 22, [1, 81, 45], ⟨45, true, (71933/250000)⟩⟩, ⟨.polynomial 23, [3, 77, 43], ⟨48, true, (317659/1000000)⟩⟩]
def state2 : List Endpoint := [⟨48, true, (317659/1000000)⟩, ⟨45, true, (71933/250000)⟩, ⟨25, true, (314681/1000000)⟩, ⟨47, true, (25433/250000)⟩, ⟨46, true, (131659/1000000)⟩, ⟨27, true, (128681/1000000)⟩, ⟨568, true, (18589/125000)⟩, ⟨256, true, (131659/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [75, 7, 11], ⟨235, true, (179419/500000)⟩⟩, ⟨.polynomial 25, [69, 13, 44], ⟨125, true, (32053/100000)⟩⟩, ⟨.polynomial 26, [9, 68, 8], ⟨258, true, (373371/1000000)⟩⟩, ⟨.polynomial 27, [19, 53, 43], ⟨359, true, (317143/1000000)⟩⟩, ⟨.polynomial 28, [61, 58, 13], ⟨137, true, (298707/1000000)⟩⟩, ⟨.polynomial 29, [62, 57, 13], ⟨139, true, (31583/100000)⟩⟩, ⟨.polynomial 30, [83], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 31, [21], ⟨13, true, (21567/200000)⟩⟩]
def state3 : List Endpoint := [⟨13, true, (21567/200000)⟩, ⟨123, true, (279/1000)⟩, ⟨139, true, (31583/100000)⟩, ⟨137, true, (298707/1000000)⟩, ⟨359, true, (317143/1000000)⟩, ⟨258, true, (373371/1000000)⟩, ⟨125, true, (32053/100000)⟩, ⟨235, true, (179419/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨13, true, (21567/200000)⟩, ⟨123, true, (279/1000)⟩, ⟨139, true, (31583/100000)⟩, ⟨137, true, (298707/1000000)⟩, ⟨359, true, (317143/1000000)⟩, ⟨258, true, (373371/1000000)⟩, ⟨125, true, (32053/100000)⟩, ⟨235, true, (179419/500000)⟩, ⟨48, true, (317659/1000000)⟩, ⟨45, true, (71933/250000)⟩, ⟨25, true, (314681/1000000)⟩, ⟨46, true, (131659/1000000)⟩, ⟨27, true, (128681/1000000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨356, true, (134179/1000000)⟩, ⟨127, true, (13453/100000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (28679537397/55000000000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨125, false, (52463386039/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 19, 20, 21, 22, 25, 28, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 45, 46, 47, 48, 50, 51, 53, 54, 55, 57, 58, 60, 61, 62, 65, 69, 70, 71, 72, 73, 74, 76, 77, 78, 81, 86, 87, 88, 90, 91, 92, 97, 99, 101] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [41], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 33, [48], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [35, 55, 63, 14, 67, 34], ⟨37, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [36, 56, 64, 15, 23, 34], ⟨78, false, (626307/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [37, 57, 65, 16, 67, 11], ⟨357, true, (8869/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [38, 58, 66, 17, 5, 6, 29], ⟨137, false, (147021/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [39, 59, 67, 18, 14, 60, 45], ⟨478, true, (148349/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [40, 60, 68, 19, 67, 12], ⟨578, true, (143863/1000000)⟩⟩]
def state4 : List Endpoint := [⟨578, true, (143863/1000000)⟩, ⟨478, true, (148349/1000000)⟩, ⟨137, false, (147021/250000)⟩, ⟨357, true, (8869/62500)⟩, ⟨78, false, (626307/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [40, 22, 70, 27, 67, 10, 44], ⟨169, true, (163929/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [6, 54, 67, 28, 17, 57, 2], ⟨468, true, (135389/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [7, 55, 68, 29, 70, 26, 2], ⟨568, true, (38731/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [42, 0, 68, 73, 76, 18, 67], ⟨236, true, (60603/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [42, 61, 67, 0, 18, 59, 53], ⟨156, true, (34333/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [43, 62, 68, 1, 28, 16, 51], ⟨167, true, (63919/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [43, 28, 27, 2, 78, 14, 31], ⟨16, true, (97981/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [43, 5, 67, 70, 25, 24, 75], ⟨56, true, (87627/250000)⟩⟩]
def state5 : List Endpoint := [⟨56, true, (87627/250000)⟩, ⟨16, true, (97981/1000000)⟩, ⟨167, true, (63919/500000)⟩, ⟨156, true, (34333/100000)⟩, ⟨236, true, (60603/500000)⟩, ⟨568, true, (38731/200000)⟩, ⟨468, true, (135389/1000000)⟩, ⟨169, true, (163929/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [44, 6, 68, 71, 69, 56, 8], ⟨567, true, (100167/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [41, 4, 63, 31, 18, 23], ⟨126, true, (2239/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [42, 55, 21, 13, 83, 28, 82], ⟨27, true, (42137/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [13, 5, 64, 65, 70, 60, 59], ⟨456, true, (25809/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [43, 11, 63, 66, 67, 24], ⟨356, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [43, 58, 59, 61, 32, 5, 6], ⟨67, true, (4507/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [44, 59, 60, 62, 77, 35, 4], ⟨267, true, (26843/250000)⟩⟩, ⟨.polynomial 34, [4, 84, 76], ⟨25, true, (88637/250000)⟩⟩]
def state6 : List Endpoint := [⟨25, true, (88637/250000)⟩, ⟨267, true, (26843/250000)⟩, ⟨67, true, (4507/31250)⟩, ⟨356, true, (34071/250000)⟩, ⟨456, true, (25809/200000)⟩, ⟨27, true, (42137/250000)⟩, ⟨126, true, (2239/15625)⟩, ⟨567, true, (100167/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 35, [35, 81, 14], ⟨48, true, (22503/62500)⟩⟩, ⟨.polynomial 36, [13, 38, 4], ⟨235, true, (389149/1000000)⟩⟩, ⟨.polynomial 37, [14, 3, 71], ⟨237, true, (160789/500000)⟩⟩, ⟨.polynomial 38, [73, 72, 13], ⟨137, true, (156919/500000)⟩⟩, ⟨.polynomial 39, [74, 71, 19], ⟨139, true, (349929/1000000)⟩⟩, ⟨.polynomial 2, [94, 89, 5, 47, 61], ⟨28, true, (56477/500000)⟩⟩, ⟨.polynomial 40, [94, 90, 0, 47, 63], ⟨18, true, (111191/1000000)⟩⟩, ⟨.polynomial 3, [94, 88, 49, 15, 62], ⟨36, true, (56253/500000)⟩⟩]
def state7 : List Endpoint := [⟨36, true, (56253/500000)⟩, ⟨18, true, (111191/1000000)⟩, ⟨28, true, (56477/500000)⟩, ⟨139, true, (349929/1000000)⟩, ⟨137, true, (156919/500000)⟩, ⟨237, true, (160789/500000)⟩, ⟨235, true, (389149/1000000)⟩, ⟨48, true, (22503/62500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨36, true, (56253/500000)⟩, ⟨18, true, (111191/1000000)⟩, ⟨28, true, (56477/500000)⟩, ⟨139, true, (349929/1000000)⟩, ⟨137, true, (156919/500000)⟩, ⟨237, true, (160789/500000)⟩, ⟨235, true, (389149/1000000)⟩, ⟨48, true, (22503/62500)⟩, ⟨25, true, (88637/250000)⟩, ⟨67, true, (4507/31250)⟩, ⟨456, true, (25809/200000)⟩, ⟨567, true, (100167/1000000)⟩, ⟨56, true, (87627/250000)⟩, ⟨236, true, (60603/500000)⟩, ⟨568, true, (38731/200000)⟩, ⟨468, true, (135389/1000000)⟩, ⟨478, true, (148349/1000000)⟩, ⟨78, false, (626307/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨45, true, (71933/250000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (28679537397/55000000000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨125, false, (52463386039/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 15, 16, 20, 21, 22, 25, 28, 29, 30, 31, 33, 41, 48, 49, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 85, 87, 88, 89, 91, 92, 93, 95, 96, 97] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 6, [64, 23, 62, 57, 33], ⟨38, true, (97783/1000000)⟩⟩, ⟨.polynomial 41, [22, 24, 58, 52, 34], ⟨138, true, (121921/1000000)⟩⟩, ⟨.polynomial 42, [56, 0, 54, 53, 22], ⟨358, true, (55201/500000)⟩⟩, ⟨.polynomial 7, [65, 58, 64, 9, 40], ⟨357, true, (145989/1000000)⟩⟩, ⟨.polynomial 43, [67, 55, 28, 25, 35], ⟨13, true, (56817/500000)⟩⟩, ⟨.polynomial 9, [0, 45, 64, 56, 32], ⟨15, true, (21771/200000)⟩⟩, ⟨.polynomial 44, [27, 18, 56, 14, 19, 0, 42], ⟨126, true, (164243/1000000)⟩⟩, ⟨.polynomial 11, [28, 68, 11, 15, 12, 1, 43], ⟨127, true, (19649/100000)⟩⟩]
def state8 : List Endpoint := [⟨127, true, (19649/100000)⟩, ⟨126, true, (164243/1000000)⟩, ⟨15, true, (21771/200000)⟩, ⟨13, true, (56817/500000)⟩, ⟨357, true, (145989/1000000)⟩, ⟨358, true, (55201/500000)⟩, ⟨138, true, (121921/1000000)⟩, ⟨38, true, (97783/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [19, 7, 57, 68, 4, 66, 25], ⟨356, true, (8773/62500)⟩⟩, ⟨.polynomial 46, [63, 2, 54, 22, 60, 65, 29], ⟨256, true, (82277/500000)⟩⟩, ⟨.polynomial 47, [18, 14, 65, 5, 71, 31, 38], ⟨27, true, (168609/1000000)⟩⟩, ⟨.polynomial 48, [33, 59, 54, 11, 18, 2, 46], ⟨346, true, (100127/1000000)⟩⟩, ⟨.polynomial 49, [20, 27, 72, 68, 14, 22, 42], ⟨46, true, (37987/250000)⟩⟩, ⟨.polynomial 50, [7, 29, 14, 57, 73, 55, 38], ⟨47, true, (108457/1000000)⟩⟩, ⟨.polynomial 51, [5, 73, 26, 17, 14, 54, 50], ⟨169, true, (83383/500000)⟩⟩, ⟨.polynomial 52, [12, 24, 75, 64, 14, 26, 51], ⟨678, true, (102977/1000000)⟩⟩]
def state9 : List Endpoint := [⟨678, true, (102977/1000000)⟩, ⟨169, true, (83383/500000)⟩, ⟨47, true, (108457/1000000)⟩, ⟨46, true, (37987/250000)⟩, ⟨346, true, (100127/1000000)⟩, ⟨27, true, (168609/1000000)⟩, ⟨256, true, (82277/500000)⟩, ⟨356, true, (8773/62500)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [80, 30, 22, 74, 24, 64, 52], ⟨268, true, (99457/1000000)⟩⟩, ⟨.polynomial 21, [6, 78, 72], ⟨25, true, (354609/1000000)⟩⟩, ⟨.polynomial 54, [18, 27, 67], ⟨37, true, (34973/100000)⟩⟩, ⟨.polynomial 22, [5, 80, 63], ⟨45, true, (294457/1000000)⟩⟩, ⟨.polynomial 23, [7, 78, 35], ⟨48, true, (380337/1000000)⟩⟩, ⟨.polynomial 55, [30, 79, 5], ⟨78, true, (340201/1000000)⟩⟩, ⟨.polynomial 56, [35, 78, 10], ⟨234, true, (314333/1000000)⟩⟩, ⟨.polynomial 24, [36, 13, 14], ⟨235, true, (26633/62500)⟩⟩]
def state10 : List Endpoint := [⟨235, true, (26633/62500)⟩, ⟨234, true, (314333/1000000)⟩, ⟨78, true, (340201/1000000)⟩, ⟨48, true, (380337/1000000)⟩, ⟨45, true, (294457/1000000)⟩, ⟨37, true, (34973/100000)⟩, ⟨25, true, (354609/1000000)⟩, ⟨268, true, (99457/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [80, 7, 39], ⟨248, true, (163923/500000)⟩⟩, ⟨.polynomial 25, [80, 17, 66], ⟨125, true, (38249/100000)⟩⟩, ⟨.polynomial 26, [16, 9, 40], ⟨258, true, (228833/500000)⟩⟩, ⟨.polynomial 29, [77, 74, 12], ⟨139, true, (176383/500000)⟩⟩, ⟨.polynomial 30, [5], ⟨123, true, (314333/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [66, 84, 90, 18, 91, 5], ⟨357, true, (150973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [67, 85, 91, 19, 25, 1, 58], ⟨137, false, (29127/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [68, 86, 92, 20, 10, 6, 74], ⟨478, true, (163381/1000000)⟩⟩]
def state11 : List Endpoint := [⟨478, true, (163381/1000000)⟩, ⟨137, false, (29127/50000)⟩, ⟨357, true, (150973/1000000)⟩, ⟨123, true, (314333/1000000)⟩, ⟨139, true, (176383/500000)⟩, ⟨258, true, (228833/500000)⟩, ⟨125, true, (38249/100000)⟩, ⟨248, true, (163923/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [69, 87, 93, 21, 92, 5], ⟨578, true, (19403/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [69, 24, 45, 33, 92, 5, 73], ⟨169, true, (196879/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [70, 4, 95, 15, 33, 69], ⟨78, false, (311073/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [53, 84, 44, 35, 14, 87, 3], ⟨468, true, (148187/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [54, 85, 45, 36, 96, 33, 3], ⟨568, true, (204903/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [72, 0, 95, 49, 101, 13, 94], ⟨236, true, (64173/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [72, 26, 94, 0, 12, 89, 83], ⟨156, true, (176589/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [73, 27, 95, 1, 31, 43, 81], ⟨167, true, (139819/1000000)⟩⟩]
def state12 : List Endpoint := [⟨167, true, (139819/1000000)⟩, ⟨156, true, (176589/500000)⟩, ⟨236, true, (64173/500000)⟩, ⟨568, true, (204903/1000000)⟩, ⟨468, true, (148187/1000000)⟩, ⟨78, false, (311073/500000)⟩, ⟨169, true, (196879/1000000)⟩, ⟨578, true, (19403/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨167, true, (139819/1000000)⟩, ⟨156, true, (176589/500000)⟩, ⟨236, true, (64173/500000)⟩, ⟨568, true, (204903/1000000)⟩, ⟨468, true, (148187/1000000)⟩, ⟨78, false, (311073/500000)⟩, ⟨169, true, (196879/1000000)⟩, ⟨578, true, (19403/125000)⟩, ⟨478, true, (163381/1000000)⟩, ⟨137, false, (29127/50000)⟩, ⟨357, true, (150973/1000000)⟩, ⟨123, true, (314333/1000000)⟩, ⟨125, true, (38249/100000)⟩, ⟨78, true, (340201/1000000)⟩, ⟨45, true, (294457/1000000)⟩, ⟨25, true, (354609/1000000)⟩, ⟨268, true, (99457/1000000)⟩, ⟨47, true, (108457/1000000)⟩, ⟨46, true, (37987/250000)⟩, ⟨27, true, (168609/1000000)⟩, ⟨256, true, (82277/500000)⟩, ⟨356, true, (8773/62500)⟩, ⟨15, true, (21771/200000)⟩, ⟨358, true, (55201/500000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨137, true, (156919/500000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (28679537397/55000000000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 18, 20, 22, 23, 26, 27, 29, 30, 31, 34, 37, 39, 44, 58, 59, 60, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [35, 4, 16, 59, 15, 14, 63], ⟨56, true, (364263/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [36, 5, 17, 60, 20, 18, 14], ⟨67, true, (77309/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [37, 6, 18, 61, 60, 49, 9], ⟨567, true, (12721/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [35, 4, 56, 24, 14, 15], ⟨126, true, (83621/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [36, 48, 29, 14, 71, 19, 70], ⟨27, true, (186671/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [14, 5, 57, 58, 62, 53, 52], ⟨456, true, (4063/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [36, 50, 51, 53, 65, 26, 2], ⟨267, true, (116557/1000000)⟩⟩, ⟨.polynomial 34, [2, 71, 65], ⟨25, true, (372671/1000000)⟩⟩]
def state13 : List Endpoint := [⟨25, true, (372671/1000000)⟩, ⟨267, true, (116557/1000000)⟩, ⟨456, true, (4063/31250)⟩, ⟨27, true, (186671/1000000)⟩, ⟨126, true, (83621/500000)⟩, ⟨567, true, (12721/125000)⟩, ⟨67, true, (77309/500000)⟩, ⟨56, true, (364263/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 35, [26, 69, 12], ⟨48, true, (78627/200000)⟩⟩, ⟨.polynomial 36, [11, 29, 30], ⟨235, true, (108317/250000)⟩⟩, ⟨.polynomial 37, [12, 3, 62], ⟨237, true, (337903/1000000)⟩⟩, ⟨.polynomial 58, [31, 27, 14], ⟨258, true, (234457/500000)⟩⟩, ⟨.polynomial 38, [65, 64, 12], ⟨137, true, (325819/1000000)⟩⟩, ⟨.polynomial 39, [66, 63, 19], ⟨139, true, (382879/1000000)⟩⟩, ⟨.polynomial 2, [81, 77, 6, 38, 53], ⟨28, true, (28803/250000)⟩⟩, ⟨.polynomial 40, [81, 78, 0, 37, 55], ⟨18, true, (22343/200000)⟩⟩]
def state14 : List Endpoint := [⟨18, true, (22343/200000)⟩, ⟨28, true, (28803/250000)⟩, ⟨139, true, (382879/1000000)⟩, ⟨137, true, (325819/1000000)⟩, ⟨258, true, (234457/500000)⟩, ⟨237, true, (337903/1000000)⟩, ⟨235, true, (108317/250000)⟩, ⟨48, true, (78627/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 3, [81, 77, 40, 15, 54], ⟨36, true, (57137/500000)⟩⟩, ⟨.polynomial 6, [84, 40, 82, 77, 53], ⟨38, true, (1987/20000)⟩⟩, ⟨.polynomial 41, [29, 41, 78, 72, 54], ⟨138, true, (131801/1000000)⟩⟩, ⟨.polynomial 42, [76, 0, 74, 73, 47], ⟨358, true, (56047/500000)⟩⟩, ⟨.polynomial 7, [85, 78, 84, 10, 60], ⟨357, true, (2374/15625)⟩⟩, ⟨.polynomial 59, [33, 67, 9, 69, 50], ⟨245, true, (198251/1000000)⟩⟩, ⟨.polynomial 60, [88, 8, 84, 33, 55], ⟨13, true, (124347/1000000)⟩⟩, ⟨.polynomial 9, [0, 66, 85, 77, 54], ⟨15, true, (55149/500000)⟩⟩]
def state15 : List Endpoint := [⟨15, true, (55149/500000)⟩, ⟨13, true, (124347/1000000)⟩, ⟨245, true, (198251/1000000)⟩, ⟨357, true, (2374/15625)⟩, ⟨358, true, (56047/500000)⟩, ⟨138, true, (131801/1000000)⟩, ⟨38, true, (1987/20000)⟩, ⟨36, true, (57137/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 11, [35, 88, 11, 16, 13, 0, 63], ⟨127, true, (107203/500000)⟩⟩, ⟨.polynomial 45, [22, 7, 77, 88, 4, 86, 30], ⟨356, true, (142703/1000000)⟩⟩, ⟨.polynomial 61, [4, 79, 20, 37, 85, 80, 54], ⟨256, true, (42943/250000)⟩⟩, ⟨.polynomial 48, [41, 78, 73, 10, 18, 1, 65], ⟨346, true, (53687/500000)⟩⟩, ⟨.polynomial 49, [20, 32, 91, 87, 13, 22, 62], ⟨46, true, (20133/125000)⟩⟩, ⟨.polynomial 50, [5, 37, 13, 76, 92, 74, 58], ⟨47, true, (22149/200000)⟩⟩, ⟨.polynomial 52, [10, 28, 93, 82, 12, 27, 69], ⟨678, true, (20989/200000)⟩⟩, ⟨.polynomial 53, [98, 34, 21, 92, 23, 82, 70], ⟨268, true, (53627/500000)⟩⟩]
def state16 : List Endpoint := [⟨268, true, (53627/500000)⟩, ⟨678, true, (20989/200000)⟩, ⟨47, true, (22149/200000)⟩, ⟨46, true, (20133/125000)⟩, ⟨346, true, (53687/500000)⟩, ⟨256, true, (42943/250000)⟩, ⟨356, true, (142703/1000000)⟩, ⟨127, true, (107203/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨268, true, (53627/500000)⟩, ⟨678, true, (20989/200000)⟩, ⟨47, true, (22149/200000)⟩, ⟨46, true, (20133/125000)⟩, ⟨346, true, (53687/500000)⟩, ⟨256, true, (42943/250000)⟩, ⟨356, true, (142703/1000000)⟩, ⟨127, true, (107203/500000)⟩, ⟨15, true, (55149/500000)⟩, ⟨358, true, (56047/500000)⟩, ⟨38, true, (1987/20000)⟩, ⟨36, true, (57137/500000)⟩, ⟨139, true, (382879/1000000)⟩, ⟨137, true, (325819/1000000)⟩, ⟨25, true, (372671/1000000)⟩, ⟨27, true, (186671/1000000)⟩, ⟨67, true, (77309/500000)⟩, ⟨56, true, (364263/1000000)⟩, ⟨236, true, (64173/500000)⟩, ⟨568, true, (204903/1000000)⟩, ⟨468, true, (148187/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (28679537397/55000000000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 14, 15, 18, 19, 24, 27, 30, 31, 34, 35, 36, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 54, [11, 16, 47], ⟨37, true, (90473/250000)⟩⟩, ⟨.polynomial 22, [3, 60, 43], ⟨45, true, (59349/200000)⟩⟩, ⟨.polynomial 23, [5, 58, 22], ⟨48, true, (402251/1000000)⟩⟩, ⟨.polynomial 55, [19, 59, 4], ⟨78, true, (352563/1000000)⟩⟩, ⟨.polynomial 56, [22, 58, 8], ⟨234, true, (4109/12500)⟩⟩, ⟨.polynomial 24, [23, 10, 11], ⟨235, true, (442821/1000000)⟩⟩, ⟨.polynomial 57, [60, 6, 26], ⟨248, true, (348441/1000000)⟩⟩, ⟨.polynomial 25, [60, 14, 46], ⟨125, true, (200203/500000)⟩⟩]
def state17 : List Endpoint := [⟨125, true, (200203/500000)⟩, ⟨248, true, (348441/1000000)⟩, ⟨235, true, (442821/1000000)⟩, ⟨234, true, (4109/12500)⟩, ⟨78, true, (352563/1000000)⟩, ⟨48, true, (402251/1000000)⟩, ⟨45, true, (59349/200000)⟩, ⟨37, true, (90473/250000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 26, [13, 8, 27], ⟨258, true, (483929/1000000)⟩⟩, ⟨.polynomial 30, [4], ⟨123, true, (4109/12500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [45, 63, 69, 25, 70, 4], ⟨357, true, (153223/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [46, 64, 70, 26, 8, 4, 52], ⟨478, true, (16911/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [47, 65, 71, 27, 70, 3], ⟨578, true, (39691/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [47, 19, 30, 24, 70, 25, 51], ⟨169, true, (213471/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [48, 3, 73, 13, 24, 47], ⟨78, false, (61973/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [36, 62, 31, 26, 13, 67, 57], ⟨456, true, (65351/500000)⟩⟩]
def state18 : List Endpoint := [⟨456, true, (65351/500000)⟩, ⟨78, false, (61973/100000)⟩, ⟨169, true, (213471/1000000)⟩, ⟨578, true, (39691/250000)⟩, ⟨478, true, (16911/100000)⟩, ⟨357, true, (153223/1000000)⟩, ⟨123, true, (4109/12500)⟩, ⟨258, true, (483929/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [37, 63, 32, 27, 13, 66, 4], ⟨468, true, (6107/40000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [38, 64, 33, 28, 75, 26, 4], ⟨568, true, (206807/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [51, 0, 74, 35, 80, 12, 73], ⟨236, true, (130117/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [51, 23, 73, 0, 26, 32, 59], ⟨167, true, (72779/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [50, 3, 20, 74, 34, 18, 78], ⟨56, true, (185143/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [51, 4, 21, 75, 36, 23, 17], ⟨67, true, (162383/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [52, 5, 22, 76, 75, 64, 9], ⟨567, true, (51133/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [50, 62, 36, 12, 85, 37, 84], ⟨27, true, (98481/500000)⟩⟩]
def state19 : List Endpoint := [⟨27, true, (98481/500000)⟩, ⟨567, true, (51133/500000)⟩, ⟨67, true, (162383/1000000)⟩, ⟨56, true, (185143/500000)⟩, ⟨167, true, (72779/500000)⟩, ⟨236, true, (130117/1000000)⟩, ⟨568, true, (206807/1000000)⟩, ⟨468, true, (6107/40000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [49, 63, 64, 66, 19, 18, 14], ⟨237, true, (69431/200000)⟩⟩, ⟨.polynomial 34, [1, 84, 78], ⟨25, true, (191481/500000)⟩⟩, ⟨.polynomial 35, [29, 82, 9], ⟨48, true, (406739/1000000)⟩⟩, ⟨.polynomial 36, [8, 32, 33], ⟨235, true, (27787/62500)⟩⟩, ⟨.polynomial 58, [33, 28, 10], ⟨258, true, (485833/1000000)⟩⟩, ⟨.polynomial 38, [77, 76, 9], ⟨137, true, (165779/500000)⟩⟩, ⟨.polynomial 39, [78, 75, 16], ⟨139, true, (399471/1000000)⟩⟩, ⟨.polynomial 2, [93, 89, 5, 41, 65], ⟨28, true, (23409/200000)⟩⟩]
def state20 : List Endpoint := [⟨28, true, (23409/200000)⟩, ⟨139, true, (399471/1000000)⟩, ⟨137, true, (165779/500000)⟩, ⟨258, true, (485833/1000000)⟩, ⟨235, true, (27787/62500)⟩, ⟨48, true, (406739/1000000)⟩, ⟨25, true, (191481/500000)⟩, ⟨237, true, (69431/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 40, [93, 90, 0, 40, 67], ⟨18, true, (112249/1000000)⟩⟩, ⟨.polynomial 3, [93, 89, 43, 12, 66], ⟨36, true, (14451/125000)⟩⟩, ⟨.polynomial 6, [96, 43, 94, 89, 65], ⟨38, true, (99559/1000000)⟩⟩, ⟨.polynomial 41, [25, 44, 90, 84, 66], ⟨138, true, (134649/1000000)⟩⟩, ⟨.polynomial 42, [88, 0, 86, 85, 59], ⟨358, true, (56291/500000)⟩⟩, ⟨.polynomial 7, [97, 90, 96, 9, 72], ⟨357, true, (76731/500000)⟩⟩, ⟨.polynomial 59, [30, 79, 9, 81, 62], ⟨245, true, (10293/50000)⟩⟩, ⟨.polynomial 60, [100, 8, 96, 29, 67], ⟨13, true, (8117/62500)⟩⟩]
def state21 : List Endpoint := [⟨13, true, (8117/62500)⟩, ⟨245, true, (10293/50000)⟩, ⟨357, true, (76731/500000)⟩, ⟨358, true, (56291/500000)⟩, ⟨138, true, (134649/1000000)⟩, ⟨38, true, (99559/1000000)⟩, ⟨36, true, (14451/125000)⟩, ⟨18, true, (112249/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨13, true, (8117/62500)⟩, ⟨245, true, (10293/50000)⟩, ⟨357, true, (76731/500000)⟩, ⟨358, true, (56291/500000)⟩, ⟨38, true, (99559/1000000)⟩, ⟨36, true, (14451/125000)⟩, ⟨18, true, (112249/1000000)⟩, ⟨28, true, (23409/200000)⟩, ⟨139, true, (399471/1000000)⟩, ⟨137, true, (165779/500000)⟩, ⟨235, true, (27787/62500)⟩, ⟨48, true, (406739/1000000)⟩, ⟨25, true, (191481/500000)⟩, ⟨237, true, (69431/200000)⟩, ⟨27, true, (98481/500000)⟩, ⟨567, true, (51133/500000)⟩, ⟨67, true, (162383/1000000)⟩, ⟨56, true, (185143/500000)⟩, ⟨236, true, (130117/1000000)⟩, ⟨568, true, (206807/1000000)⟩, ⟨468, true, (6107/40000)⟩, ⟨456, true, (65351/500000)⟩, ⟨78, false, (61973/100000)⟩, ⟨478, true, (16911/100000)⟩, ⟨123, true, (4109/12500)⟩, ⟨45, true, (59349/200000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (28679537397/55000000000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 28, 30, 38, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 9, [0, 43, 60, 52, 31], ⟨15, true, (111043/1000000)⟩⟩, ⟨.polynomial 11, [25, 63, 10, 13, 14, 0, 40], ⟨127, true, (8949/40000)⟩⟩, ⟨.polynomial 45, [17, 6, 52, 63, 4, 61, 24], ⟨356, true, (143603/1000000)⟩⟩, ⟨.polynomial 61, [4, 54, 24, 27, 60, 55, 31], ⟨256, true, (8783/50000)⟩⟩, ⟨.polynomial 48, [29, 53, 49, 9, 15, 1, 42], ⟨346, true, (110391/1000000)⟩⟩, ⟨.polynomial 49, [17, 25, 66, 62, 12, 26, 39], ⟨46, true, (82661/500000)⟩⟩, ⟨.polynomial 50, [5, 29, 12, 52, 67, 50, 35], ⟨47, true, (111707/1000000)⟩⟩, ⟨.polynomial 52, [10, 23, 68, 57, 11, 22, 46], ⟨678, true, (10611/100000)⟩⟩]
def state22 : List Endpoint := [⟨678, true, (10611/100000)⟩, ⟨47, true, (111707/1000000)⟩, ⟨46, true, (82661/500000)⟩, ⟨346, true, (110391/1000000)⟩, ⟨256, true, (8783/50000)⟩, ⟨356, true, (143603/1000000)⟩, ⟨127, true, (8949/40000)⟩, ⟨15, true, (111043/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 53, [73, 27, 18, 67, 20, 57, 47], ⟨268, true, (439/4000)⟩⟩, ⟨.polynomial 54, [14, 25, 59], ⟨37, true, (370991/1000000)⟩⟩, ⟨.polynomial 22, [3, 72, 56], ⟨45, true, (297707/1000000)⟩⟩, ⟨.polynomial 23, [5, 70, 31], ⟨48, true, (410997/1000000)⟩⟩, ⟨.polynomial 55, [28, 71, 4], ⟨78, true, (361493/1000000)⟩⟩, ⟨.polynomial 56, [31, 70, 8], ⟨234, true, (83377/250000)⟩⟩, ⟨.polynomial 24, [32, 10, 11], ⟨235, true, (22469/50000)⟩⟩, ⟨.polynomial 57, [72, 6, 35], ⟨248, true, (14217/40000)⟩⟩]
def state23 : List Endpoint := [⟨248, true, (14217/40000)⟩, ⟨235, true, (22469/50000)⟩, ⟨234, true, (83377/250000)⟩, ⟨78, true, (361493/1000000)⟩, ⟨48, true, (410997/1000000)⟩, ⟨45, true, (297707/1000000)⟩, ⟨37, true, (370991/1000000)⟩, ⟨268, true, (439/4000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 26, [12, 7, 35], ⟨258, true, (492217/1000000)⟩⟩, ⟨.polynomial 30, [3], ⟨123, true, (83377/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [58, 74, 80, 32, 81, 3], ⟨357, true, (154107/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [59, 75, 81, 33, 7, 3, 64], ⟨478, true, (17123/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [60, 76, 82, 34, 81, 3], ⟨578, true, (159881/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [60, 18, 38, 26, 81, 29, 64], ⟨169, true, (27809/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [61, 3, 84, 12, 26, 60], ⟨78, false, (77353/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [62, 4, 85, 13, 22, 75], ⟨157, true, (2329/25000)⟩⟩]
def state24 : List Endpoint := [⟨157, true, (2329/25000)⟩, ⟨78, false, (77353/125000)⟩, ⟨169, true, (27809/125000)⟩, ⟨578, true, (159881/1000000)⟩, ⟨478, true, (17123/100000)⟩, ⟨357, true, (154107/1000000)⟩, ⟨123, true, (83377/250000)⟩, ⟨258, true, (492217/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [50, 74, 40, 29, 13, 79, 70], ⟨456, true, (131221/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [51, 75, 41, 30, 13, 78, 5], ⟨468, true, (154523/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [52, 76, 42, 31, 87, 29, 5], ⟨568, true, (103719/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [4, 19, 86, 43, 92, 40, 85], ⟨236, true, (26239/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [65, 23, 85, 0, 26, 37, 72], ⟨167, true, (464/3125)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [64, 3, 20, 86, 41, 18, 90], ⟨56, true, (373509/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [65, 4, 21, 87, 44, 23, 17], ⟨67, true, (33373/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [66, 5, 22, 88, 87, 77, 10], ⟨567, true, (12803/125000)⟩⟩]
def state25 : List Endpoint := [⟨567, true, (12803/125000)⟩, ⟨67, true, (33373/200000)⟩, ⟨56, true, (373509/1000000)⟩, ⟨167, true, (464/3125)⟩, ⟨236, true, (26239/200000)⟩, ⟨568, true, (103719/500000)⟩, ⟨468, true, (154523/1000000)⟩, ⟨456, true, (131221/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [64, 8, 41, 13, 97, 44, 96], ⟨27, true, (101343/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [63, 9, 77, 79, 19, 18, 15], ⟨237, true, (35223/100000)⟩⟩, ⟨.polynomial 34, [1, 96, 90], ⟨25, true, (194343/500000)⟩⟩, ⟨.polynomial 35, [29, 94, 9], ⟨48, true, (82569/200000)⟩⟩, ⟨.polynomial 62, [74, 6, 95], ⟨568, false, (204993/500000)⟩⟩, ⟨.polynomial 36, [9, 33, 34], ⟨235, true, (225229/500000)⟩⟩, ⟨.polynomial 63, [94, 36, 14], ⟨125, true, (81977/200000)⟩⟩, ⟨.polynomial 58, [35, 30, 12], ⟨258, true, (30803/62500)⟩⟩]
def state26 : List Endpoint := [⟨258, true, (30803/62500)⟩, ⟨125, true, (81977/200000)⟩, ⟨235, true, (225229/500000)⟩, ⟨568, false, (204993/500000)⟩, ⟨48, true, (82569/200000)⟩, ⟨25, true, (194343/500000)⟩, ⟨237, true, (35223/100000)⟩, ⟨27, true, (101343/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨258, true, (30803/62500)⟩, ⟨125, true, (81977/200000)⟩, ⟨235, true, (225229/500000)⟩, ⟨568, false, (204993/500000)⟩, ⟨48, true, (82569/200000)⟩, ⟨25, true, (194343/500000)⟩, ⟨237, true, (35223/100000)⟩, ⟨27, true, (101343/500000)⟩, ⟨567, true, (12803/125000)⟩, ⟨67, true, (33373/200000)⟩, ⟨56, true, (373509/1000000)⟩, ⟨167, true, (464/3125)⟩, ⟨236, true, (26239/200000)⟩, ⟨568, true, (103719/500000)⟩, ⟨468, true, (154523/1000000)⟩, ⟨456, true, (131221/1000000)⟩, ⟨157, true, (2329/25000)⟩, ⟨78, false, (77353/125000)⟩, ⟨169, true, (27809/125000)⟩, ⟨478, true, (17123/100000)⟩, ⟨123, true, (83377/250000)⟩, ⟨45, true, (297707/1000000)⟩, ⟨356, true, (143603/1000000)⟩, ⟨15, true, (111043/1000000)⟩, ⟨13, true, (8117/62500)⟩, ⟨358, true, (56291/500000)⟩, ⟨38, true, (99559/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (28679537397/55000000000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 29, 37, 39, 40, 43, 44, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 38, [52, 51, 11], ⟨137, true, (4181/12500)⟩⟩, ⟨.polynomial 39, [53, 50, 19], ⟨139, true, (51059/125000)⟩⟩, ⟨.polynomial 64, [49, 47, 18], ⟨145, true, (6979/25000)⟩⟩, ⟨.polynomial 2, [69, 65, 8, 29, 43], ⟨28, true, (58893/500000)⟩⟩, ⟨.polynomial 65, [28, 66, 30, 27, 44], ⟨18, true, (28861/250000)⟩⟩, ⟨.polynomial 6, [71, 30, 69, 64, 42], ⟨38, true, (99619/1000000)⟩⟩, ⟨.polynomial 41, [26, 31, 65, 59, 43], ⟨138, true, (67789/500000)⟩⟩, ⟨.polynomial 42, [63, 0, 61, 60, 36], ⟨358, true, (112741/1000000)⟩⟩]
def state27 : List Endpoint := [⟨358, true, (112741/1000000)⟩, ⟨138, true, (67789/500000)⟩, ⟨38, true, (99619/1000000)⟩, ⟨18, true, (28861/250000)⟩, ⟨28, true, (58893/500000)⟩, ⟨145, true, (6979/25000)⟩, ⟨139, true, (51059/125000)⟩, ⟨137, true, (4181/12500)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 7, [72, 65, 71, 10, 49], ⟨357, true, (154253/1000000)⟩⟩, ⟨.polynomial 66, [32, 0, 72, 62, 49], ⟨157, true, (46589/500000)⟩⟩, ⟨.polynomial 59, [11, 56, 10, 7, 40], ⟨245, true, (209337/1000000)⟩⟩, ⟨.polynomial 60, [76, 9, 72, 31, 45], ⟨13, true, (33083/250000)⟩⟩, ⟨.polynomial 9, [0, 56, 73, 65, 44], ⟨15, true, (891/8000)⟩⟩, ⟨.polynomial 67, [23, 63, 73, 35, 16], ⟨36, true, (1173/10000)⟩⟩, ⟨.polynomial 11, [34, 77, 13, 19, 20, 1, 54], ⟨127, true, (228471/1000000)⟩⟩, ⟨.polynomial 45, [23, 9, 66, 77, 6, 75, 32], ⟨356, true, (4499/31250)⟩⟩]
def state28 : List Endpoint := [⟨356, true, (4499/31250)⟩, ⟨127, true, (228471/1000000)⟩, ⟨36, true, (1173/10000)⟩, ⟨15, true, (891/8000)⟩, ⟨13, true, (33083/250000)⟩, ⟨245, true, (209337/1000000)⟩, ⟨157, true, (46589/500000)⟩, ⟨357, true, (154253/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 61, [5, 68, 31, 36, 74, 69, 45], ⟨256, true, (177217/1000000)⟩⟩, ⟨.polynomial 48, [38, 67, 63, 3, 21, 1, 56], ⟨346, true, (22369/200000)⟩⟩, ⟨.polynomial 49, [23, 32, 80, 76, 14, 33, 53], ⟨46, true, (83707/500000)⟩⟩, ⟨.polynomial 50, [6, 38, 14, 66, 81, 64, 49], ⟨47, true, (112409/1000000)⟩⟩, ⟨.polynomial 52, [12, 29, 82, 71, 14, 28, 60], ⟨678, true, (106741/1000000)⟩⟩, ⟨.polynomial 53, [87, 34, 23, 81, 26, 71, 61], ⟨268, true, (111047/1000000)⟩⟩, ⟨.polynomial 54, [8, 31, 73], ⟨37, true, (75433/200000)⟩⟩, ⟨.polynomial 22, [3, 86, 70], ⟨45, true, (298409/1000000)⟩⟩]
def state29 : List Endpoint := [⟨45, true, (298409/1000000)⟩, ⟨37, true, (75433/200000)⟩, ⟨268, true, (111047/1000000)⟩, ⟨678, true, (106741/1000000)⟩, ⟨47, true, (112409/1000000)⟩, ⟨46, true, (83707/500000)⟩, ⟨346, true, (22369/200000)⟩, ⟨256, true, (177217/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 23, [5, 84, 38], ⟨48, true, (414937/1000000)⟩⟩, ⟨.polynomial 55, [34, 85, 4], ⟨78, true, (183303/500000)⟩⟩, ⟨.polynomial 56, [38, 84, 8], ⟨234, true, (8401/25000)⟩⟩, ⟨.polynomial 24, [39, 10, 11], ⟨235, true, (22619/50000)⟩⟩, ⟨.polynomial 57, [86, 6, 42], ⟨248, true, (35857/100000)⟩⟩, ⟨.polynomial 26, [12, 7, 42], ⟨258, true, (247851/500000)⟩⟩, ⟨.polynomial 68, [77, 75, 20], ⟨145, true, (139589/500000)⟩⟩, ⟨.polynomial 30, [4], ⟨123, true, (8401/25000)⟩⟩]
def state30 : List Endpoint := [⟨123, true, (8401/25000)⟩, ⟨145, true, (139589/500000)⟩, ⟨258, true, (247851/500000)⟩, ⟨248, true, (35857/100000)⟩, ⟨235, true, (22619/50000)⟩, ⟨234, true, (8401/25000)⟩, ⟨78, true, (183303/500000)⟩, ⟨48, true, (414937/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 32, [1], ⟨134, false, (360411/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [74, 90, 96, 40, 97, 5], ⟨357, true, (9657/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [75, 91, 97, 41, 9, 5, 80], ⟨478, true, (34437/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [76, 92, 98, 42, 97, 5], ⟨578, true, (160351/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [76, 20, 46, 22, 97, 34, 80], ⟨169, true, (45487/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [77, 3, 100, 14, 31, 76], ⟨78, false, (154603/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [78, 4, 101, 15, 25, 91], ⟨157, true, (9327/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [66, 90, 48, 25, 15, 95, 86], ⟨456, true, (131543/1000000)⟩⟩]
def state31 : List Endpoint := [⟨456, true, (131543/1000000)⟩, ⟨157, true, (9327/100000)⟩, ⟨78, false, (154603/250000)⟩, ⟨169, true, (45487/200000)⟩, ⟨578, true, (160351/1000000)⟩, ⟨478, true, (34437/200000)⟩, ⟨357, true, (9657/62500)⟩, ⟨134, false, (360411/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨456, true, (131543/1000000)⟩, ⟨157, true, (9327/100000)⟩, ⟨78, false, (154603/250000)⟩, ⟨169, true, (45487/200000)⟩, ⟨578, true, (160351/1000000)⟩, ⟨478, true, (34437/200000)⟩, ⟨357, true, (9657/62500)⟩, ⟨134, false, (360411/500000)⟩, ⟨123, true, (8401/25000)⟩, ⟨235, true, (22619/50000)⟩, ⟨234, true, (8401/25000)⟩, ⟨78, true, (183303/500000)⟩, ⟨48, true, (414937/1000000)⟩, ⟨45, true, (298409/1000000)⟩, ⟨268, true, (111047/1000000)⟩, ⟨678, true, (106741/1000000)⟩, ⟨47, true, (112409/1000000)⟩, ⟨46, true, (83707/500000)⟩, ⟨346, true, (22369/200000)⟩, ⟨256, true, (177217/1000000)⟩, ⟨356, true, (4499/31250)⟩, ⟨127, true, (228471/1000000)⟩, ⟨36, true, (1173/10000)⟩, ⟨15, true, (891/8000)⟩, ⟨13, true, (33083/250000)⟩, ⟨358, true, (112741/1000000)⟩, ⟨38, true, (99619/1000000)⟩, ⟨137, true, (4181/12500)⟩, ⟨25, true, (194343/500000)⟩, ⟨237, true, (35223/100000)⟩, ⟨27, true, (101343/500000)⟩, ⟨67, true, (33373/200000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (28679537397/55000000000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 32, 34, 39, 45, 46, 47, 49, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [32, 55, 31, 22, 12, 58, 5], ⟨468, true, (19437/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [33, 56, 32, 23, 67, 26, 5], ⟨568, true, (207759/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [4, 17, 66, 33, 72, 31, 65], ⟨236, true, (8249/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [45, 21, 65, 0, 24, 30, 52], ⟨167, true, (4687/31250)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [44, 3, 18, 66, 32, 17, 70], ⟨56, true, (375421/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [45, 4, 19, 67, 35, 21, 16], ⟨67, true, (169497/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [46, 5, 20, 68, 67, 57, 10], ⟨567, true, (10249/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [44, 8, 34, 13, 77, 35, 76], ⟨27, true, (205837/1000000)⟩⟩]
def state32 : List Endpoint := [⟨27, true, (205837/1000000)⟩, ⟨567, true, (10249/100000)⟩, ⟨67, true, (169497/1000000)⟩, ⟨56, true, (375421/1000000)⟩, ⟨167, true, (4687/31250)⟩, ⟨236, true, (8249/62500)⟩, ⟨568, true, (207759/1000000)⟩, ⟨468, true, (19437/125000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [43, 9, 57, 59, 18, 17, 16], ⟨237, true, (354837/1000000)⟩⟩, ⟨.polynomial 34, [1, 76, 70], ⟨25, true, (391837/1000000)⟩⟩, ⟨.polynomial 35, [27, 74, 9], ⟨48, true, (41591/100000)⟩⟩, ⟨.polynomial 62, [54, 6, 75], ⟨568, false, (204037/500000)⟩⟩, ⟨.polynomial 36, [9, 31, 32], ⟨235, true, (453169/1000000)⟩⟩, ⟨.polynomial 63, [74, 34, 14], ⟨125, true, (414741/1000000)⟩⟩, ⟨.polynomial 58, [33, 28, 12], ⟨258, true, (496023/1000000)⟩⟩, ⟨.polynomial 38, [71, 70, 11], ⟨137, true, (20999/62500)⟩⟩]
def state33 : List Endpoint := [⟨137, true, (20999/62500)⟩, ⟨258, true, (496023/1000000)⟩, ⟨125, true, (414741/1000000)⟩, ⟨235, true, (453169/1000000)⟩, ⟨568, false, (204037/500000)⟩, ⟨48, true, (41591/100000)⟩, ⟨25, true, (391837/1000000)⟩, ⟨237, true, (354837/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 39, [72, 69, 19], ⟨139, true, (82687/200000)⟩⟩, ⟨.polynomial 64, [68, 66, 18], ⟨145, true, (27927/100000)⟩⟩, ⟨.polynomial 2, [88, 84, 8, 44, 62], ⟨28, true, (118171/1000000)⟩⟩, ⟨.polynomial 65, [43, 85, 45, 42, 63], ⟨18, true, (117437/1000000)⟩⟩, ⟨.polynomial 6, [90, 45, 88, 83, 61], ⟨38, true, (49819/500000)⟩⟩, ⟨.polynomial 41, [29, 46, 84, 78, 62], ⟨138, true, (34007/250000)⟩⟩, ⟨.polynomial 42, [82, 0, 80, 79, 29], ⟨358, true, (56423/500000)⟩⟩, ⟨.polynomial 7, [91, 84, 90, 10, 68], ⟨357, true, (77309/500000)⟩⟩]
def state34 : List Endpoint := [⟨357, true, (77309/500000)⟩, ⟨358, true, (56423/500000)⟩, ⟨138, true, (34007/250000)⟩, ⟨38, true, (49819/500000)⟩, ⟨18, true, (117437/1000000)⟩, ⟨28, true, (118171/1000000)⟩, ⟨145, true, (27927/100000)⟩, ⟨139, true, (82687/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 66, [47, 0, 91, 81, 68], ⟨157, true, (93283/1000000)⟩⟩, ⟨.polynomial 59, [11, 75, 10, 7, 59], ⟨245, true, (52749/250000)⟩⟩, ⟨.polynomial 60, [95, 9, 91, 34, 64], ⟨13, true, (33417/250000)⟩⟩, ⟨.polynomial 9, [0, 75, 92, 84, 63], ⟨15, true, (22311/200000)⟩⟩, ⟨.polynomial 67, [23, 82, 92, 48, 16], ⟨36, true, (3699/31250)⟩⟩, ⟨.polynomial 11, [37, 96, 13, 19, 20, 1, 73], ⟨127, true, (115509/500000)⟩⟩, ⟨.polynomial 45, [23, 9, 85, 96, 6, 94, 32], ⟨356, true, (36033/250000)⟩⟩, ⟨.polynomial 61, [5, 87, 31, 39, 93, 88, 38], ⟨256, true, (89043/500000)⟩⟩]
def state35 : List Endpoint := [⟨256, true, (89043/500000)⟩, ⟨356, true, (36033/250000)⟩, ⟨127, true, (115509/500000)⟩, ⟨36, true, (3699/31250)⟩, ⟨15, true, (22311/200000)⟩, ⟨13, true, (33417/250000)⟩, ⟨245, true, (52749/250000)⟩, ⟨157, true, (93283/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨256, true, (89043/500000)⟩, ⟨356, true, (36033/250000)⟩, ⟨127, true, (115509/500000)⟩, ⟨36, true, (3699/31250)⟩, ⟨15, true, (22311/200000)⟩, ⟨13, true, (33417/250000)⟩, ⟨157, true, (93283/1000000)⟩, ⟨358, true, (56423/500000)⟩, ⟨38, true, (49819/500000)⟩, ⟨18, true, (117437/1000000)⟩, ⟨28, true, (118171/1000000)⟩, ⟨139, true, (82687/200000)⟩, ⟨137, true, (20999/62500)⟩, ⟨235, true, (453169/1000000)⟩, ⟨48, true, (41591/100000)⟩, ⟨25, true, (391837/1000000)⟩, ⟨237, true, (354837/1000000)⟩, ⟨27, true, (205837/1000000)⟩, ⟨567, true, (10249/100000)⟩, ⟨67, true, (169497/1000000)⟩, ⟨56, true, (375421/1000000)⟩, ⟨236, true, (8249/62500)⟩, ⟨568, true, (207759/1000000)⟩, ⟨468, true, (19437/125000)⟩, ⟨456, true, (131543/1000000)⟩, ⟨478, true, (34437/200000)⟩, ⟨45, true, (298409/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (28679537397/55000000000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 7, 9, 11, 12, 13, 15, 16, 19, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 37, 45, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 48, [26, 49, 45, 3, 14, 1, 38], ⟨346, true, (56307/500000)⟩⟩, ⟨.polynomial 49, [16, 24, 62, 58, 11, 25, 35], ⟨46, true, (168557/1000000)⟩⟩, ⟨.polynomial 50, [6, 27, 11, 48, 63, 46, 31], ⟨47, true, (56397/500000)⟩⟩, ⟨.polynomial 52, [10, 22, 64, 53, 11, 21, 42], ⟨678, true, (107109/1000000)⟩⟩, ⟨.polynomial 53, [69, 26, 17, 63, 19, 53, 43], ⟨268, true, (111703/1000000)⟩⟩, ⟨.polynomial 54, [8, 24, 55], ⟨37, true, (76173/200000)⟩⟩, ⟨.polynomial 22, [3, 68, 52], ⟨45, true, (149397/500000)⟩⟩, ⟨.polynomial 23, [5, 66, 30], ⟨48, true, (417053/1000000)⟩⟩]
def state36 : List Endpoint := [⟨48, true, (417053/1000000)⟩, ⟨45, true, (149397/500000)⟩, ⟨37, true, (76173/200000)⟩, ⟨268, true, (111703/1000000)⟩, ⟨678, true, (107109/1000000)⟩, ⟨47, true, (56397/500000)⟩, ⟨46, true, (168557/1000000)⟩, ⟨346, true, (56307/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 55, [27, 67, 4], ⟨78, true, (184803/500000)⟩⟩, ⟨.polynomial 56, [30, 66, 8], ⟨234, true, (168799/500000)⟩⟩, ⟨.polynomial 24, [31, 10, 11], ⟨235, true, (227101/500000)⟩⟩, ⟨.polynomial 57, [68, 6, 34], ⟨248, true, (360199/1000000)⟩⟩, ⟨.polynomial 26, [12, 7, 34], ⟨258, true, (124387/250000)⟩⟩, ⟨.polynomial 68, [59, 57, 19], ⟨145, true, (279283/1000000)⟩⟩, ⟨.polynomial 30, [4], ⟨123, true, (168799/500000)⟩⟩, ⟨.polynomial 32, [1], ⟨134, false, (720717/1000000)⟩⟩]
def state37 : List Endpoint := [⟨134, false, (720717/1000000)⟩, ⟨123, true, (168799/500000)⟩, ⟨145, true, (279283/1000000)⟩, ⟨258, true, (124387/250000)⟩, ⟨248, true, (360199/1000000)⟩, ⟨235, true, (227101/500000)⟩, ⟨234, true, (168799/500000)⟩, ⟨78, true, (184803/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [56, 72, 78, 33, 79, 5], ⟨357, true, (154757/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [57, 73, 79, 34, 9, 5, 62], ⟨478, true, (17269/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [58, 74, 80, 35, 79, 5], ⟨578, true, (160599/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [58, 20, 39, 22, 79, 30, 62], ⟨169, true, (230249/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [59, 3, 82, 14, 28, 58], ⟨78, false, (123633/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [60, 4, 83, 15, 25, 73], ⟨157, true, (93333/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [49, 72, 41, 25, 15, 77, 68], ⟨456, true, (8233/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [50, 73, 42, 26, 15, 76, 5], ⟨468, true, (3901/25000)⟩⟩]
def state38 : List Endpoint := [⟨468, true, (3901/25000)⟩, ⟨456, true, (8233/62500)⟩, ⟨157, true, (93333/1000000)⟩, ⟨78, false, (123633/200000)⟩, ⟨169, true, (230249/1000000)⟩, ⟨578, true, (160599/1000000)⟩, ⟨478, true, (17269/100000)⟩, ⟨357, true, (154757/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [51, 74, 43, 27, 85, 31, 5], ⟨568, true, (51989/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [4, 21, 84, 44, 90, 41, 83], ⟨236, true, (16549/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [63, 25, 83, 0, 28, 38, 70], ⟨167, true, (150789/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [62, 3, 22, 84, 42, 20, 88], ⟨56, true, (2353/6250)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [63, 4, 23, 85, 45, 25, 19], ⟨67, true, (170979/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [64, 5, 24, 86, 85, 75, 10], ⟨567, true, (4101/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [62, 8, 42, 13, 95, 45, 94], ⟨27, true, (3243/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [61, 9, 75, 77, 21, 20, 16], ⟨237, true, (178219/500000)⟩⟩]
def state39 : List Endpoint := [⟨237, true, (178219/500000)⟩, ⟨27, true, (3243/15625)⟩, ⟨567, true, (4101/40000)⟩, ⟨67, true, (170979/1000000)⟩, ⟨56, true, (2353/6250)⟩, ⟨167, true, (150789/1000000)⟩, ⟨236, true, (16549/125000)⟩, ⟨568, true, (51989/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨237, true, (178219/500000)⟩, ⟨27, true, (3243/15625)⟩, ⟨567, true, (4101/40000)⟩, ⟨67, true, (170979/1000000)⟩, ⟨56, true, (2353/6250)⟩, ⟨167, true, (150789/1000000)⟩, ⟨236, true, (16549/125000)⟩, ⟨568, true, (51989/250000)⟩, ⟨468, true, (3901/25000)⟩, ⟨456, true, (8233/62500)⟩, ⟨157, true, (93333/1000000)⟩, ⟨78, false, (123633/200000)⟩, ⟨169, true, (230249/1000000)⟩, ⟨478, true, (17269/100000)⟩, ⟨134, false, (720717/1000000)⟩, ⟨123, true, (168799/500000)⟩, ⟨45, true, (149397/500000)⟩, ⟨268, true, (111703/1000000)⟩, ⟨46, true, (168557/1000000)⟩, ⟨256, true, (89043/500000)⟩, ⟨356, true, (36033/250000)⟩, ⟨127, true, (115509/500000)⟩, ⟨15, true, (22311/200000)⟩, ⟨13, true, (33417/250000)⟩, ⟨358, true, (56423/500000)⟩, ⟨38, true, (49819/500000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (28679537397/55000000000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 25, 27, 30, 32, 33, 34, 36, 37, 39, 40, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 34, [1, 61, 55], ⟨25, true, (24597/62500)⟩⟩, ⟨.polynomial 35, [19, 59, 9], ⟨48, true, (417597/1000000)⟩⟩, ⟨.polynomial 62, [39, 6, 60], ⟨568, false, (81403/200000)⟩⟩, ⟨.polynomial 36, [9, 22, 23], ⟨235, true, (45461/100000)⟩⟩, ⟨.polynomial 63, [59, 25, 14], ⟨125, true, (417351/1000000)⟩⟩, ⟨.polynomial 58, [24, 22, 12], ⟨258, true, (99549/200000)⟩⟩, ⟨.polynomial 38, [56, 55, 11], ⟨137, true, (336789/1000000)⟩⟩, ⟨.polynomial 39, [57, 54, 19], ⟨139, true, (416249/1000000)⟩⟩]
def state40 : List Endpoint := [⟨139, true, (416249/1000000)⟩, ⟨137, true, (336789/1000000)⟩, ⟨258, true, (99549/200000)⟩, ⟨125, true, (417351/1000000)⟩, ⟨235, true, (45461/100000)⟩, ⟨568, false, (81403/200000)⟩, ⟨48, true, (417597/1000000)⟩, ⟨25, true, (24597/62500)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 64, [53, 51, 18], ⟨145, true, (279333/1000000)⟩⟩, ⟨.polynomial 2, [73, 69, 8, 34, 47], ⟨28, true, (59187/500000)⟩⟩, ⟨.polynomial 65, [33, 70, 35, 32, 48], ⟨18, true, (59259/500000)⟩⟩, ⟨.polynomial 6, [75, 35, 73, 68, 46], ⟨38, true, (99651/1000000)⟩⟩, ⟨.polynomial 41, [27, 36, 69, 63, 47], ⟨138, true, (34077/250000)⟩⟩, ⟨.polynomial 42, [67, 0, 65, 64, 27], ⟨358, true, (11291/100000)⟩⟩, ⟨.polynomial 7, [76, 69, 75, 10, 53], ⟨357, true, (38703/250000)⟩⟩, ⟨.polynomial 66, [37, 0, 76, 66, 53], ⟨157, true, (4667/50000)⟩⟩]
def state41 : List Endpoint := [⟨157, true, (4667/50000)⟩, ⟨357, true, (38703/250000)⟩, ⟨358, true, (11291/100000)⟩, ⟨138, true, (34077/250000)⟩, ⟨38, true, (99651/1000000)⟩, ⟨18, true, (59259/500000)⟩, ⟨28, true, (59187/500000)⟩, ⟨145, true, (279333/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 59, [11, 60, 10, 7, 44], ⟨245, true, (42379/200000)⟩⟩, ⟨.polynomial 60, [80, 9, 76, 32, 49], ⟨13, true, (8403/62500)⟩⟩, ⟨.polynomial 9, [0, 60, 77, 69, 48], ⟨15, true, (5583/50000)⟩⟩, ⟨.polynomial 67, [23, 67, 77, 39, 16], ⟨36, true, (29739/250000)⟩⟩, ⟨.polynomial 11, [35, 81, 13, 19, 20, 1, 58], ⟨127, true, (232449/1000000)⟩⟩, ⟨.polynomial 45, [23, 9, 70, 81, 6, 79, 32], ⟨356, true, (144227/1000000)⟩⟩, ⟨.polynomial 61, [5, 72, 31, 37, 78, 73, 36], ⟨256, true, (178599/1000000)⟩⟩, ⟨.polynomial 48, [39, 71, 67, 3, 21, 1, 60], ⟨346, true, (1413/12500)⟩⟩]
def state42 : List Endpoint := [⟨346, true, (1413/12500)⟩, ⟨256, true, (178599/1000000)⟩, ⟨356, true, (144227/1000000)⟩, ⟨127, true, (232449/1000000)⟩, ⟨36, true, (29739/250000)⟩, ⟨15, true, (5583/50000)⟩, ⟨13, true, (8403/62500)⟩, ⟨245, true, (42379/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 49, [23, 32, 84, 80, 14, 33, 57], ⟨46, true, (16919/100000)⟩⟩, ⟨.polynomial 50, [6, 38, 14, 70, 85, 68, 53], ⟨47, true, (56501/500000)⟩⟩, ⟨.polynomial 52, [12, 29, 86, 75, 14, 28, 64], ⟨678, true, (53659/500000)⟩⟩, ⟨.polynomial 53, [91, 34, 23, 85, 26, 75, 65], ⟨268, true, (56029/500000)⟩⟩, ⟨.polynomial 54, [8, 31, 77], ⟨37, true, (76587/200000)⟩⟩, ⟨.polynomial 22, [3, 90, 74], ⟨45, true, (149501/500000)⟩⟩, ⟨.polynomial 23, [5, 88, 38], ⟨48, true, (41823/100000)⟩⟩, ⟨.polynomial 55, [34, 89, 4], ⟨78, true, (371297/1000000)⟩⟩]
def state43 : List Endpoint := [⟨78, true, (371297/1000000)⟩, ⟨48, true, (41823/100000)⟩, ⟨45, true, (149501/500000)⟩, ⟨37, true, (76587/200000)⟩, ⟨268, true, (56029/500000)⟩, ⟨678, true, (53659/500000)⟩, ⟨47, true, (56501/500000)⟩, ⟨46, true, (16919/100000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 56, [38, 88, 8], ⟨234, true, (5288/15625)⟩⟩, ⟨.polynomial 24, [39, 10, 11], ⟨235, true, (227609/500000)⟩⟩, ⟨.polynomial 57, [90, 6, 42], ⟨248, true, (180549/500000)⟩⟩, ⟨.polynomial 26, [12, 7, 42], ⟨258, true, (498613/1000000)⟩⟩, ⟨.polynomial 68, [81, 79, 20], ⟨145, true, (13967/50000)⟩⟩, ⟨.polynomial 30, [4], ⟨123, true, (5288/15625)⟩⟩, ⟨.polynomial 32, [1], ⟨134, false, (36033/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [78, 94, 100, 40, 101, 5], ⟨357, true, (77447/500000)⟩⟩]
def state44 : List Endpoint := [⟨357, true, (77447/500000)⟩, ⟨134, false, (36033/50000)⟩, ⟨123, true, (5288/15625)⟩, ⟨145, true, (13967/50000)⟩, ⟨258, true, (498613/1000000)⟩, ⟨248, true, (180549/500000)⟩, ⟨235, true, (227609/500000)⟩, ⟨234, true, (5288/15625)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨357, true, (77447/500000)⟩, ⟨134, false, (36033/50000)⟩, ⟨123, true, (5288/15625)⟩, ⟨258, true, (498613/1000000)⟩, ⟨248, true, (180549/500000)⟩, ⟨235, true, (227609/500000)⟩, ⟨234, true, (5288/15625)⟩, ⟨78, true, (371297/1000000)⟩, ⟨48, true, (41823/100000)⟩, ⟨45, true, (149501/500000)⟩, ⟨37, true, (76587/200000)⟩, ⟨268, true, (56029/500000)⟩, ⟨678, true, (53659/500000)⟩, ⟨47, true, (56501/500000)⟩, ⟨46, true, (16919/100000)⟩, ⟨346, true, (1413/12500)⟩, ⟨256, true, (178599/1000000)⟩, ⟨356, true, (144227/1000000)⟩, ⟨127, true, (232449/1000000)⟩, ⟨36, true, (29739/250000)⟩, ⟨15, true, (5583/50000)⟩, ⟨13, true, (8403/62500)⟩, ⟨358, true, (11291/100000)⟩, ⟨38, true, (99651/1000000)⟩, ⟨139, true, (416249/1000000)⟩, ⟨137, true, (336789/1000000)⟩, ⟨25, true, (24597/62500)⟩, ⟨237, true, (178219/500000)⟩, ⟨27, true, (3243/15625)⟩, ⟨67, true, (170979/1000000)⟩, ⟨56, true, (2353/6250)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (28679537397/55000000000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 28, 32, 33, 39, 40, 41, 43, 44, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [44, 60, 66, 28, 8, 4, 49], ⟨478, true, (17297/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [45, 61, 67, 29, 66, 4], ⟨578, true, (160743/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [45, 19, 32, 21, 66, 26, 49], ⟨169, true, (57961/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [46, 3, 69, 13, 26, 45], ⟨78, false, (618027/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [47, 4, 70, 14, 24, 60], ⟨157, true, (93369/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [36, 59, 34, 24, 14, 64, 55], ⟨456, true, (131831/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [37, 60, 35, 25, 14, 63, 5], ⟨468, true, (78171/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [38, 61, 36, 26, 72, 29, 5], ⟨568, true, (208071/1000000)⟩⟩]
def state45 : List Endpoint := [⟨568, true, (208071/1000000)⟩, ⟨468, true, (78171/500000)⟩, ⟨456, true, (131831/1000000)⟩, ⟨157, true, (93369/1000000)⟩, ⟨78, false, (618027/1000000)⟩, ⟨169, true, (57961/250000)⟩, ⟨578, true, (160743/1000000)⟩, ⟨478, true, (17297/100000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [4, 20, 71, 37, 77, 35, 70], ⟨236, true, (132641/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [50, 24, 70, 0, 27, 34, 57], ⟨167, true, (37809/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [49, 3, 21, 71, 36, 19, 75], ⟨56, true, (377059/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [50, 4, 22, 72, 39, 24, 18], ⟨67, true, (42949/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [51, 5, 23, 73, 72, 62, 10], ⟨567, true, (20509/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [49, 8, 38, 13, 82, 39, 81], ⟨27, true, (41697/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [48, 9, 62, 64, 20, 19, 16], ⟨237, true, (357301/1000000)⟩⟩, ⟨.polynomial 34, [1, 81, 75], ⟨25, true, (78897/200000)⟩⟩]
def state46 : List Endpoint := [⟨25, true, (78897/200000)⟩, ⟨237, true, (357301/1000000)⟩, ⟨27, true, (41697/200000)⟩, ⟨567, true, (20509/200000)⟩, ⟨67, true, (42949/250000)⟩, ⟨56, true, (377059/1000000)⟩, ⟨167, true, (37809/250000)⟩, ⟨236, true, (132641/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 35, [30, 79, 9], ⟨48, true, (104633/250000)⟩⟩, ⟨.polynomial 62, [59, 6, 80], ⟨568, false, (101609/250000)⟩⟩, ⟨.polynomial 36, [9, 34, 35], ⟨235, true, (455467/1000000)⟩⟩, ⟨.polynomial 63, [79, 37, 14], ⟨125, true, (209409/500000)⟩⟩, ⟨.polynomial 58, [36, 31, 12], ⟨258, true, (62341/125000)⟩⟩, ⟨.polynomial 38, [76, 75, 11], ⟨137, true, (84309/250000)⟩⟩, ⟨.polynomial 39, [77, 74, 19], ⟨139, true, (104461/250000)⟩⟩, ⟨.polynomial 64, [73, 71, 18], ⟨145, true, (279369/1000000)⟩⟩]
def state47 : List Endpoint := [⟨145, true, (279369/1000000)⟩, ⟨139, true, (104461/250000)⟩, ⟨137, true, (84309/250000)⟩, ⟨258, true, (62341/125000)⟩, ⟨125, true, (209409/500000)⟩, ⟨235, true, (455467/1000000)⟩, ⟨568, false, (101609/250000)⟩, ⟨48, true, (104633/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 2, [93, 89, 8, 47, 67], ⟨28, true, (59243/500000)⟩⟩, ⟨.polynomial 65, [46, 90, 48, 45, 68], ⟨18, true, (119149/1000000)⟩⟩, ⟨.polynomial 6, [95, 48, 93, 88, 66], ⟨38, true, (99659/1000000)⟩⟩, ⟨.polynomial 41, [29, 49, 89, 83, 67], ⟨138, true, (68231/500000)⟩⟩, ⟨.polynomial 42, [87, 0, 85, 84, 29], ⟨358, true, (56473/500000)⟩⟩, ⟨.polynomial 7, [96, 89, 95, 10, 73], ⟨357, true, (9683/62500)⟩⟩, ⟨.polynomial 66, [50, 0, 96, 86, 73], ⟨157, true, (93373/1000000)⟩⟩, ⟨.polynomial 59, [11, 80, 10, 7, 64], ⟨245, true, (106203/500000)⟩⟩]
def state48 : List Endpoint := [⟨245, true, (106203/500000)⟩, ⟨157, true, (93373/1000000)⟩, ⟨357, true, (9683/62500)⟩, ⟨358, true, (56473/500000)⟩, ⟨138, true, (68231/500000)⟩, ⟨38, true, (99659/1000000)⟩, ⟨18, true, (119149/1000000)⟩, ⟨28, true, (59243/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨245, true, (106203/500000)⟩, ⟨157, true, (93373/1000000)⟩, ⟨357, true, (9683/62500)⟩, ⟨358, true, (56473/500000)⟩, ⟨38, true, (99659/1000000)⟩, ⟨18, true, (119149/1000000)⟩, ⟨28, true, (59243/500000)⟩, ⟨139, true, (104461/250000)⟩, ⟨137, true, (84309/250000)⟩, ⟨235, true, (455467/1000000)⟩, ⟨568, false, (101609/250000)⟩, ⟨48, true, (104633/250000)⟩, ⟨25, true, (78897/200000)⟩, ⟨237, true, (357301/1000000)⟩, ⟨27, true, (41697/200000)⟩, ⟨567, true, (20509/200000)⟩, ⟨67, true, (42949/250000)⟩, ⟨56, true, (377059/1000000)⟩, ⟨236, true, (132641/1000000)⟩, ⟨568, true, (208071/1000000)⟩, ⟨468, true, (78171/500000)⟩, ⟨456, true, (131831/1000000)⟩, ⟨78, false, (618027/1000000)⟩, ⟨478, true, (17297/100000)⟩, ⟨134, false, (36033/50000)⟩, ⟨123, true, (5288/15625)⟩, ⟨47, true, (56501/500000)⟩, ⟨356, true, (144227/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (28679537397/55000000000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 5, 6, 7, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 28, 31, 33, 34, 45, 49, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 60, [65, 7, 61, 25, 34], ⟨13, true, (134881/1000000)⟩⟩, ⟨.polynomial 9, [0, 45, 62, 54, 33], ⟨15, true, (55859/500000)⟩⟩, ⟨.polynomial 67, [19, 52, 62, 29, 12], ⟨36, true, (119279/1000000)⟩⟩, ⟨.polynomial 11, [28, 66, 11, 15, 16, 1, 43], ⟨127, true, (233231/1000000)⟩⟩, ⟨.polynomial 45, [19, 8, 55, 66, 6, 64, 26], ⟨356, true, (144281/1000000)⟩⟩, ⟨.polynomial 61, [5, 57, 26, 30, 63, 58, 29], ⟨256, true, (178879/1000000)⟩⟩, ⟨.polynomial 69, [32, 56, 29, 3, 17, 57, 28], ⟨346, true, (113367/1000000)⟩⟩, ⟨.polynomial 49, [19, 27, 69, 65, 13, 28, 42], ⟨46, true, (169539/1000000)⟩⟩]
def state49 : List Endpoint := [⟨46, true, (169539/1000000)⟩, ⟨346, true, (113367/1000000)⟩, ⟨256, true, (178879/1000000)⟩, ⟨356, true, (144281/1000000)⟩, ⟨127, true, (233231/1000000)⟩, ⟨36, true, (119279/1000000)⟩, ⟨15, true, (55859/500000)⟩, ⟨13, true, (134881/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 50, [6, 31, 13, 55, 70, 53, 38], ⟨47, true, (56561/500000)⟩⟩, ⟨.polynomial 52, [12, 25, 71, 60, 13, 24, 49], ⟨678, true, (107433/1000000)⟩⟩, ⟨.polynomial 53, [76, 29, 19, 70, 22, 60, 50], ⟨268, true, (112261/1000000)⟩⟩, ⟨.polynomial 54, [8, 27, 62], ⟨37, true, (15363/40000)⟩⟩, ⟨.polynomial 22, [3, 75, 59], ⟨45, true, (149561/500000)⟩⟩, ⟨.polynomial 23, [5, 73, 33], ⟨48, true, (418881/1000000)⟩⟩, ⟨.polynomial 55, [30, 74, 4], ⟨78, true, (372229/1000000)⟩⟩, ⟨.polynomial 56, [33, 73, 8], ⟨234, true, (5297/15625)⟩⟩]
def state50 : List Endpoint := [⟨234, true, (5297/15625)⟩, ⟨78, true, (372229/1000000)⟩, ⟨48, true, (418881/1000000)⟩, ⟨45, true, (149561/500000)⟩, ⟨37, true, (15363/40000)⟩, ⟨268, true, (112261/1000000)⟩, ⟨678, true, (107433/1000000)⟩, ⟨47, true, (56561/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 24, [34, 10, 11], ⟨235, true, (455801/1000000)⟩⟩, ⟨.polynomial 57, [75, 6, 37], ⟨248, true, (361603/1000000)⟩⟩, ⟨.polynomial 26, [12, 7, 37], ⟨258, true, (499211/1000000)⟩⟩, ⟨.polynomial 68, [66, 64, 20], ⟨145, true, (279373/1000000)⟩⟩, ⟨.polynomial 30, [4], ⟨123, true, (5297/15625)⟩⟩, ⟨.polynomial 32, [1], ⟨134, false, (720627/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [63, 79, 85, 36, 86, 5], ⟨357, true, (154973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [64, 80, 86, 37, 9, 5, 69], ⟨478, true, (86563/500000)⟩⟩]
def state51 : List Endpoint := [⟨478, true, (86563/500000)⟩, ⟨357, true, (154973/1000000)⟩, ⟨134, false, (720627/1000000)⟩, ⟨123, true, (5297/15625)⟩, ⟨145, true, (279373/1000000)⟩, ⟨258, true, (499211/1000000)⟩, ⟨248, true, (361603/1000000)⟩, ⟨235, true, (455801/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [65, 81, 87, 38, 86, 5], ⟨578, true, (20103/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [65, 20, 42, 22, 86, 32, 69], ⟨169, true, (29093/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [66, 3, 89, 14, 30, 65], ⟨78, false, (617947/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [67, 4, 90, 15, 25, 80], ⟨157, true, (93389/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [68, 5, 91, 16, 89, 35, 72], ⟨179, true, (127467/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [57, 80, 45, 26, 16, 85, 76], ⟨456, true, (131889/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [58, 81, 46, 27, 16, 84, 6], ⟨468, true, (156509/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [59, 82, 47, 28, 93, 34, 6], ⟨568, true, (104067/500000)⟩⟩]
def state52 : List Endpoint := [⟨568, true, (104067/500000)⟩, ⟨468, true, (156509/1000000)⟩, ⟨456, true, (131889/1000000)⟩, ⟨179, true, (127467/1000000)⟩, ⟨157, true, (93389/1000000)⟩, ⟨78, false, (617947/1000000)⟩, ⟨169, true, (29093/125000)⟩, ⟨578, true, (20103/125000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [5, 22, 92, 48, 98, 45, 91], ⟨236, true, (16597/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [71, 26, 91, 0, 29, 41, 78], ⟨167, true, (151503/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [70, 3, 23, 92, 46, 21, 96], ⟨56, true, (377379/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [71, 4, 24, 93, 49, 26, 20], ⟨67, true, (172247/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [72, 5, 25, 94, 93, 83, 11], ⟨567, true, (102557/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [70, 9, 45, 14, 103, 49, 102], ⟨27, true, (104499/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [69, 10, 83, 85, 22, 21, 17], ⟨237, true, (178939/500000)⟩⟩, ⟨.polynomial 34, [1, 102, 96], ⟨25, true, (197499/500000)⟩⟩]
def state53 : List Endpoint := [⟨25, true, (197499/500000)⟩, ⟨237, true, (178939/500000)⟩, ⟨27, true, (104499/500000)⟩, ⟨567, true, (102557/1000000)⟩, ⟨67, true, (172247/1000000)⟩, ⟨56, true, (377379/1000000)⟩, ⟨167, true, (151503/1000000)⟩, ⟨236, true, (16597/125000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨25, true, (197499/500000)⟩, ⟨237, true, (178939/500000)⟩, ⟨27, true, (104499/500000)⟩, ⟨567, true, (102557/1000000)⟩, ⟨67, true, (172247/1000000)⟩, ⟨56, true, (377379/1000000)⟩, ⟨167, true, (151503/1000000)⟩, ⟨236, true, (16597/125000)⟩, ⟨568, true, (104067/500000)⟩, ⟨468, true, (156509/1000000)⟩, ⟨456, true, (131889/1000000)⟩, ⟨179, true, (127467/1000000)⟩, ⟨157, true, (93389/1000000)⟩, ⟨78, false, (617947/1000000)⟩, ⟨169, true, (29093/125000)⟩, ⟨478, true, (86563/500000)⟩, ⟨134, false, (720627/1000000)⟩, ⟨123, true, (5297/15625)⟩, ⟨268, true, (112261/1000000)⟩, ⟨47, true, (56561/500000)⟩, ⟨46, true, (169539/1000000)⟩, ⟨256, true, (178879/1000000)⟩, ⟨356, true, (144281/1000000)⟩, ⟨127, true, (233231/1000000)⟩, ⟨15, true, (55859/500000)⟩, ⟨13, true, (134881/1000000)⟩, ⟨358, true, (56473/500000)⟩, ⟨38, true, (99659/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (28679537397/55000000000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 29, 31, 32, 34, 35, 36, 38, 39, 43, 44, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 35, [20, 60, 9], ⟨48, true, (52381/125000)⟩⟩, ⟨.polynomial 62, [40, 6, 61], ⟨568, false, (101529/250000)⟩⟩, ⟨.polynomial 36, [9, 23, 24], ⟨235, true, (7124/15625)⟩⟩, ⟨.polynomial 63, [60, 26, 15], ⟨125, true, (20981/50000)⟩⟩, ⟨.polynomial 58, [25, 22, 12], ⟨258, true, (249637/500000)⟩⟩, ⟨.polynomial 38, [57, 56, 11], ⟨137, true, (337503/1000000)⟩⟩, ⟨.polynomial 39, [58, 55, 20], ⟨139, true, (52343/125000)⟩⟩, ⟨.polynomial 64, [54, 52, 19], ⟨145, true, (279389/1000000)⟩⟩]
def state54 : List Endpoint := [⟨145, true, (279389/1000000)⟩, ⟨139, true, (52343/125000)⟩, ⟨137, true, (337503/1000000)⟩, ⟨258, true, (249637/500000)⟩, ⟨125, true, (20981/50000)⟩, ⟨235, true, (7124/15625)⟩, ⟨568, false, (101529/250000)⟩, ⟨48, true, (52381/125000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 2, [74, 70, 8, 35, 48], ⟨28, true, (29637/250000)⟩⟩, ⟨.polynomial 65, [34, 71, 36, 33, 49], ⟨18, true, (239/2000)⟩⟩, ⟨.polynomial 6, [76, 36, 74, 69, 47], ⟨38, true, (6229/62500)⟩⟩, ⟨.polynomial 41, [28, 37, 70, 64, 48], ⟨138, true, (34141/250000)⟩⟩, ⟨.polynomial 42, [68, 0, 66, 65, 28], ⟨358, true, (14121/125000)⟩⟩, ⟨.polynomial 7, [77, 70, 76, 10, 54], ⟨357, true, (154991/1000000)⟩⟩, ⟨.polynomial 66, [38, 0, 77, 67, 54], ⟨157, true, (93391/1000000)⟩⟩, ⟨.polynomial 59, [11, 61, 10, 7, 45], ⟨245, true, (212689/1000000)⟩⟩]
def state55 : List Endpoint := [⟨245, true, (212689/1000000)⟩, ⟨157, true, (93391/1000000)⟩, ⟨357, true, (154991/1000000)⟩, ⟨358, true, (14121/125000)⟩, ⟨138, true, (34141/250000)⟩, ⟨38, true, (6229/62500)⟩, ⟨18, true, (239/2000)⟩, ⟨28, true, (29637/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 60, [81, 9, 77, 33, 50], ⟨13, true, (27029/200000)⟩⟩, ⟨.polynomial 9, [0, 61, 78, 70, 49], ⟨15, true, (55877/500000)⟩⟩, ⟨.polynomial 67, [23, 68, 78, 40, 16], ⟨36, true, (119459/1000000)⟩⟩, ⟨.polynomial 11, [36, 82, 13, 19, 20, 1, 59], ⟨127, true, (116849/500000)⟩⟩, ⟨.polynomial 45, [23, 9, 71, 82, 6, 80, 33], ⟨356, true, (18039/125000)⟩⟩, ⟨.polynomial 61, [5, 73, 31, 38, 79, 74, 37], ⟨256, true, (179057/1000000)⟩⟩, ⟨.polynomial 69, [41, 72, 37, 3, 21, 73, 35], ⟨346, true, (56779/500000)⟩⟩, ⟨.polynomial 49, [23, 32, 85, 81, 14, 33, 58], ⟨46, true, (169731/1000000)⟩⟩]
def state56 : List Endpoint := [⟨46, true, (169731/1000000)⟩, ⟨346, true, (56779/500000)⟩, ⟨256, true, (179057/1000000)⟩, ⟨356, true, (18039/125000)⟩, ⟨127, true, (116849/500000)⟩, ⟨36, true, (119459/1000000)⟩, ⟨15, true, (55877/500000)⟩, ⟨13, true, (27029/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 50, [6, 39, 14, 71, 86, 69, 54], ⟨47, true, (113189/1000000)⟩⟩, ⟨.polynomial 52, [12, 29, 87, 76, 14, 28, 65], ⟨678, true, (53749/500000)⟩⟩, ⟨.polynomial 53, [92, 34, 23, 86, 26, 76, 66], ⟨268, true, (112371/1000000)⟩⟩, ⟨.polynomial 70, [24, 38, 23, 75, 44, 70, 60], ⟨279, true, (146799/1000000)⟩⟩, ⟨.polynomial 54, [9, 32, 79], ⟨37, true, (192353/500000)⟩⟩, ⟨.polynomial 22, [4, 92, 76], ⟨45, true, (299189/1000000)⟩⟩, ⟨.polynomial 23, [6, 90, 39], ⟨48, true, (10481/25000)⟩⟩, ⟨.polynomial 55, [35, 91, 5], ⟨78, true, (74549/200000)⟩⟩]
def state57 : List Endpoint := [⟨78, true, (74549/200000)⟩, ⟨48, true, (10481/25000)⟩, ⟨45, true, (299189/1000000)⟩, ⟨37, true, (192353/500000)⟩, ⟨279, true, (146799/1000000)⟩, ⟨268, true, (112371/1000000)⟩, ⟨678, true, (53749/500000)⟩, ⟨47, true, (113189/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨78, true, (74549/200000)⟩, ⟨48, true, (10481/25000)⟩, ⟨45, true, (299189/1000000)⟩, ⟨37, true, (192353/500000)⟩, ⟨279, true, (146799/1000000)⟩, ⟨268, true, (112371/1000000)⟩, ⟨678, true, (53749/500000)⟩, ⟨47, true, (113189/1000000)⟩, ⟨46, true, (169731/1000000)⟩, ⟨346, true, (56779/500000)⟩, ⟨256, true, (179057/1000000)⟩, ⟨356, true, (18039/125000)⟩, ⟨127, true, (116849/500000)⟩, ⟨36, true, (119459/1000000)⟩, ⟨15, true, (55877/500000)⟩, ⟨157, true, (93391/1000000)⟩, ⟨358, true, (14121/125000)⟩, ⟨38, true, (6229/62500)⟩, ⟨139, true, (52343/125000)⟩, ⟨137, true, (337503/1000000)⟩, ⟨25, true, (197499/500000)⟩, ⟨237, true, (178939/500000)⟩, ⟨27, true, (104499/500000)⟩, ⟨67, true, (172247/1000000)⟩, ⟨56, true, (377379/1000000)⟩, ⟨236, true, (16597/125000)⟩, ⟨568, true, (104067/500000)⟩, ⟨468, true, (156509/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (28679537397/55000000000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 19, 21, 25, 26, 32, 33, 34, 36, 37, 39, 40, 41, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 56, [25, 58, 9], ⟨234, true, (169667/500000)⟩⟩, ⟨.polynomial 24, [26, 11, 12], ⟨235, true, (91229/200000)⟩⟩, ⟨.polynomial 57, [60, 7, 29], ⟨248, true, (9047/25000)⟩⟩, ⟨.polynomial 26, [13, 8, 29], ⟨258, true, (249781/500000)⟩⟩, ⟨.polynomial 71, [61, 8, 47], ⟨259, true, (332799/1000000)⟩⟩, ⟨.polynomial 68, [52, 50, 20], ⟨145, true, (279391/1000000)⟩⟩, ⟨.polynomial 30, [5], ⟨123, true, (169667/500000)⟩⟩, ⟨.polynomial 32, [1], ⟨134, false, (720609/1000000)⟩⟩]
def state58 : List Endpoint := [⟨134, false, (720609/1000000)⟩, ⟨123, true, (169667/500000)⟩, ⟨145, true, (279391/1000000)⟩, ⟨259, true, (332799/1000000)⟩, ⟨258, true, (249781/500000)⟩, ⟨248, true, (9047/25000)⟩, ⟨235, true, (91229/200000)⟩, ⟨234, true, (169667/500000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [49, 65, 71, 30, 72, 6], ⟨357, true, (155019/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [50, 66, 72, 31, 10, 6, 55], ⟨478, true, (173211/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [51, 67, 73, 32, 72, 6], ⟨578, true, (160871/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [51, 22, 35, 24, 72, 29, 55], ⟨169, true, (933/4000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [52, 3, 75, 15, 29, 51], ⟨78, false, (617901/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [53, 4, 76, 16, 27, 66], ⟨157, true, (93401/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [54, 5, 77, 17, 75, 32, 58], ⟨179, true, (63781/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [43, 66, 38, 28, 17, 71, 62], ⟨456, true, (1649/12500)⟩⟩]
def state59 : List Endpoint := [⟨456, true, (1649/12500)⟩, ⟨179, true, (63781/500000)⟩, ⟨157, true, (93401/1000000)⟩, ⟨78, false, (617901/1000000)⟩, ⟨169, true, (933/4000)⟩, ⟨578, true, (160871/1000000)⟩, ⟨478, true, (173211/1000000)⟩, ⟨357, true, (155019/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [44, 67, 39, 29, 17, 70, 6], ⟨468, true, (78301/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [45, 68, 40, 30, 79, 33, 6], ⟨568, true, (52043/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [5, 24, 78, 41, 84, 39, 77], ⟨236, true, (66433/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [57, 28, 77, 0, 31, 38, 64], ⟨167, true, (151661/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [56, 3, 25, 78, 40, 22, 82], ⟨56, true, (75511/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [57, 4, 26, 79, 43, 28, 21], ⟨67, true, (10781/62500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [58, 5, 27, 80, 79, 69, 11], ⟨567, true, (102563/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [56, 9, 42, 14, 89, 43, 88], ⟨27, true, (209287/1000000)⟩⟩]
def state60 : List Endpoint := [⟨27, true, (209287/1000000)⟩, ⟨567, true, (102563/1000000)⟩, ⟨67, true, (10781/62500)⟩, ⟨56, true, (75511/200000)⟩, ⟨167, true, (151661/1000000)⟩, ⟨236, true, (66433/500000)⟩, ⟨568, true, (52043/250000)⟩, ⟨468, true, (78301/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [55, 10, 69, 71, 23, 22, 17], ⟨237, true, (358207/1000000)⟩⟩, ⟨.polynomial 34, [1, 88, 82], ⟨25, true, (395287/1000000)⟩⟩, ⟨.polynomial 35, [34, 86, 9], ⟨48, true, (419333/1000000)⟩⟩, ⟨.polynomial 62, [66, 6, 87], ⟨568, false, (20297/50000)⟩⟩, ⟨.polynomial 36, [9, 38, 39], ⟨235, true, (91247/200000)⟩⟩, ⟨.polynomial 63, [86, 41, 15], ⟨125, true, (420099/1000000)⟩⟩, ⟨.polynomial 58, [40, 35, 12], ⟨258, true, (1249/2500)⟩⟩, ⟨.polynomial 38, [83, 82, 11], ⟨137, true, (337661/1000000)⟩⟩]
def state61 : List Endpoint := [⟨137, true, (337661/1000000)⟩, ⟨258, true, (1249/2500)⟩, ⟨125, true, (420099/1000000)⟩, ⟨235, true, (91247/200000)⟩, ⟨568, false, (20297/50000)⟩, ⟨48, true, (419333/1000000)⟩, ⟨25, true, (395287/1000000)⟩, ⟨237, true, (358207/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 39, [84, 81, 20], ⟨139, true, (1677/4000)⟩⟩, ⟨.polynomial 64, [80, 78, 19], ⟨145, true, (279401/1000000)⟩⟩, ⟨.polynomial 72, [11, 77, 76], ⟨569, true, (288563/1000000)⟩⟩, ⟨.polynomial 2, [101, 97, 9, 52, 75], ⟨28, true, (118583/1000000)⟩⟩, ⟨.polynomial 6, [102, 52, 100, 95, 73], ⟨38, true, (49833/500000)⟩⟩, ⟨.polynomial 41, [30, 53, 96, 90, 74], ⟨138, true, (136623/1000000)⟩⟩, ⟨.polynomial 42, [94, 0, 92, 91, 30], ⟨358, true, (112981/1000000)⟩⟩, ⟨.polynomial 7, [103, 96, 102, 10, 80], ⟨357, true, (155031/1000000)⟩⟩]
def state62 : List Endpoint := [⟨357, true, (155031/1000000)⟩, ⟨358, true, (112981/1000000)⟩, ⟨138, true, (136623/1000000)⟩, ⟨38, true, (49833/500000)⟩, ⟨28, true, (118583/1000000)⟩, ⟨569, true, (288563/1000000)⟩, ⟨145, true, (279401/1000000)⟩, ⟨139, true, (1677/4000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨357, true, (155031/1000000)⟩, ⟨358, true, (112981/1000000)⟩, ⟨38, true, (49833/500000)⟩, ⟨28, true, (118583/1000000)⟩, ⟨569, true, (288563/1000000)⟩, ⟨145, true, (279401/1000000)⟩, ⟨139, true, (1677/4000)⟩, ⟨137, true, (337661/1000000)⟩, ⟨258, true, (1249/2500)⟩, ⟨125, true, (420099/1000000)⟩, ⟨235, true, (91247/200000)⟩, ⟨568, false, (20297/50000)⟩, ⟨48, true, (419333/1000000)⟩, ⟨25, true, (395287/1000000)⟩, ⟨237, true, (358207/1000000)⟩, ⟨27, true, (209287/1000000)⟩, ⟨567, true, (102563/1000000)⟩, ⟨67, true, (10781/62500)⟩, ⟨56, true, (75511/200000)⟩, ⟨236, true, (66433/500000)⟩, ⟨568, true, (52043/250000)⟩, ⟨468, true, (78301/500000)⟩, ⟨456, true, (1649/12500)⟩, ⟨179, true, (63781/500000)⟩, ⟨78, false, (617901/1000000)⟩, ⟨478, true, (173211/1000000)⟩, ⟨134, false, (720609/1000000)⟩, ⟨123, true, (169667/500000)⟩, ⟨259, true, (332799/1000000)⟩, ⟨47, true, (113189/1000000)⟩, ⟨356, true, (18039/125000)⟩, ⟨15, true, (55877/500000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (28679537397/55000000000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 27, 30, 32, 33, 35, 47, 51, 54, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 66, [31, 0, 64, 55, 43], ⟨157, true, (93403/1000000)⟩⟩, ⟨.polynomial 59, [10, 49, 9, 6, 35], ⟨245, true, (212857/1000000)⟩⟩, ⟨.polynomial 60, [68, 8, 64, 29, 40], ⟨13, true, (135293/1000000)⟩⟩, ⟨.polynomial 9, [0, 49, 65, 58, 39], ⟨15, true, (55887/500000)⟩⟩, ⟨.polynomial 73, [61, 50, 10, 9, 41], ⟨149, true, (178677/1000000)⟩⟩, ⟨.polynomial 67, [23, 57, 66, 35, 16], ⟨36, true, (59779/500000)⟩⟩, ⟨.polynomial 44, [33, 24, 60, 19, 25, 2, 49], ⟨126, true, (41011/200000)⟩⟩, ⟨.polynomial 11, [34, 71, 14, 20, 21, 3, 50], ⟨127, true, (46793/200000)⟩⟩]
def state63 : List Endpoint := [⟨127, true, (46793/200000)⟩, ⟨126, true, (41011/200000)⟩, ⟨36, true, (59779/500000)⟩, ⟨149, true, (178677/1000000)⟩, ⟨15, true, (55887/500000)⟩, ⟨13, true, (135293/1000000)⟩, ⟨245, true, (212857/1000000)⟩, ⟨157, true, (93403/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 45, [24, 10, 61, 71, 8, 69, 32], ⟨356, true, (14433/100000)⟩⟩, ⟨.polynomial 61, [7, 63, 31, 36, 68, 64, 35], ⟨256, true, (179157/1000000)⟩⟩, ⟨.polynomial 74, [0, 16, 14, 37, 38, 64, 47], ⟨269, true, (232723/1000000)⟩⟩, ⟨.polynomial 69, [40, 63, 36, 5, 23, 64, 35], ⟨346, true, (1776/15625)⟩⟩, ⟨.polynomial 49, [25, 33, 75, 71, 15, 34, 51], ⟨46, true, (169839/1000000)⟩⟩, ⟨.polynomial 52, [14, 30, 76, 66, 15, 29, 56], ⟨678, true, (107533/1000000)⟩⟩, ⟨.polynomial 53, [81, 34, 24, 75, 27, 66, 57], ⟨268, true, (56219/500000)⟩⟩, ⟨.polynomial 70, [25, 38, 24, 65, 42, 60, 52], ⟨279, true, (73489/500000)⟩⟩]
def state64 : List Endpoint := [⟨279, true, (73489/500000)⟩, ⟨268, true, (56219/500000)⟩, ⟨678, true, (107533/1000000)⟩, ⟨46, true, (169839/1000000)⟩, ⟨346, true, (1776/15625)⟩, ⟨269, true, (232723/1000000)⟩, ⟨256, true, (179157/1000000)⟩, ⟨356, true, (14433/100000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨279, true, (73489/500000)⟩, ⟨268, true, (56219/500000)⟩, ⟨678, true, (107533/1000000)⟩, ⟨46, true, (169839/1000000)⟩, ⟨346, true, (1776/15625)⟩, ⟨269, true, (232723/1000000)⟩, ⟨256, true, (179157/1000000)⟩, ⟨356, true, (14433/100000)⟩, ⟨127, true, (46793/200000)⟩, ⟨126, true, (41011/200000)⟩, ⟨36, true, (59779/500000)⟩, ⟨149, true, (178677/1000000)⟩, ⟨15, true, (55887/500000)⟩, ⟨157, true, (93403/1000000)⟩, ⟨38, true, (49833/500000)⟩, ⟨569, true, (288563/1000000)⟩, ⟨139, true, (1677/4000)⟩, ⟨237, true, (358207/1000000)⟩, ⟨27, true, (209287/1000000)⟩, ⟨67, true, (10781/62500)⟩, ⟨236, true, (66433/500000)⟩, ⟨568, true, (52043/250000)⟩, ⟨468, true, (78301/500000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (31657/55000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 18, 20, 22, 30, 31, 33, 35, 36, 37, 48, 49, 51, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 69, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 54, [10, 19, 37], ⟨37, true, (192527/500000)⟩⟩, ⟨.polynomial 23, [4, 44, 23], ⟨48, true, (419441/1000000)⟩⟩, ⟨.polynomial 56, [22, 43, 6], ⟨234, true, (33953/100000)⟩⟩, ⟨.polynomial 24, [23, 9, 10], ⟨235, true, (456353/1000000)⟩⟩, ⟨.polynomial 75, [24, 9, 40], ⟨239, true, (458589/1000000)⟩⟩, ⟨.polynomial 57, [46, 6, 27], ⟨248, true, (9051/25000)⟩⟩, ⟨.polynomial 25, [46, 14, 19], ⟨125, true, (26273/62500)⟩⟩, ⟨.polynomial 26, [13, 8, 28], ⟨258, true, (499767/1000000)⟩⟩]
def state65 : List Endpoint := [⟨258, true, (499767/1000000)⟩, ⟨125, true, (26273/62500)⟩, ⟨248, true, (9051/25000)⟩, ⟨239, true, (458589/1000000)⟩, ⟨235, true, (456353/1000000)⟩, ⟨234, true, (33953/100000)⟩, ⟨48, true, (419441/1000000)⟩, ⟨37, true, (192527/500000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 71, [48, 8, 39], ⟨259, true, (166489/500000)⟩⟩, ⟨.polynomial 68, [44, 42, 22], ⟨145, true, (279403/1000000)⟩⟩, ⟨.polynomial 30, [7], ⟨123, true, (33953/100000)⟩⟩, ⟨.polynomial 32, [1], ⟨134, false, (720597/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [42, 52, 58, 30, 59, 8], ⟨357, true, (155047/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [43, 53, 59, 31, 11, 7, 47], ⟨478, true, (8663/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [44, 54, 60, 32, 59, 6], ⟨578, true, (160899/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [44, 2, 61, 14, 29, 43], ⟨78, false, (617873/1000000)⟩⟩]
def state66 : List Endpoint := [⟨78, false, (617873/1000000)⟩, ⟨578, true, (160899/1000000)⟩, ⟨478, true, (8663/50000)⟩, ⟨357, true, (155047/1000000)⟩, ⟨134, false, (720597/1000000)⟩, ⟨123, true, (33953/100000)⟩, ⟨145, true, (279403/1000000)⟩, ⟨259, true, (166489/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [45, 3, 62, 15, 28, 54], ⟨157, true, (2919/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [46, 4, 63, 16, 61, 33, 49], ⟨179, true, (1994/15625)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [41, 55, 37, 28, 16, 57, 4], ⟨468, true, (156653/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [3, 21, 62, 38, 68, 36, 61], ⟨236, true, (132917/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [47, 24, 61, 0, 13, 58, 10], ⟨156, true, (362101/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [47, 2, 22, 62, 61, 56, 6], ⟨567, true, (102567/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [47, 5, 55, 57, 63, 28, 31], ⟨267, true, (62513/500000)⟩⟩]
def state67 : List Endpoint := [⟨267, true, (62513/500000)⟩, ⟨567, true, (102567/1000000)⟩, ⟨156, true, (362101/1000000)⟩, ⟨236, true, (132917/1000000)⟩, ⟨468, true, (156653/1000000)⟩, ⟨179, true, (1994/15625)⟩, ⟨157, true, (2919/31250)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-419441/1000000),[])]
def factor1 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-33953/100000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[1]), ((-456353/1000000),[])]
def factor3 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-458589/1000000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-33953/100000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-9051/25000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-166489/500000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [((-347/500),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor9 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-1677/4000),[])]
def factor10 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-288563/1000000),[])]
def factor11 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-362101/1000000),[])]
def factor12 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-62513/500000),[])]
def factor13 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-102567/1000000),[])]
def factor14 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-14433/100000),[])]
def factor15 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-155047/1000000),[])]
def factor16 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-232723/1000000),[])]
def factor17 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-73489/500000),[])]
def factor18 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5]),(-1,[3])]
def factor22 : Polynomial := [(1,[4]),(-1,[3])]
def factor23 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((720597/1000000),[])]
def factor24 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-178677/1000000),[])]
def factor25 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-1994/15625),[])]
def factor26 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
def factor33 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor38 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[2]),(-1,[4])]
def factor40 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state67, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (419441/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((419441/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (33953/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((33953/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (456353/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((456353/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (458589/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((458589/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (33953/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((33953/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (9051/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((9051/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (166489/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((166489/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (1677/4000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((1677/4000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (288563/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((288563/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (362101/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((362101/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (62513/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((62513/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (102567/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((102567/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (14433/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((14433/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (155047/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((155047/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (232723/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((232723/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (73489/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((73489/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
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
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨134, false, (720597/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((720597/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (178677/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((178677/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (1994/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((1994/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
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
  · have he := p.projected_budgets.2.t5
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((124229/1000000),(573551/1000000)), ((61873/500000),(206939/500000)), ((291159/500000),(872319/1000000)), ((67171/125000),(852603/1000000)), ((540459/1000000),(872319/1000000)), ((67171/125000),(875767/1000000)), ((228017/500000),(699377/1000000)), ((108599/500000),(114557/250000)), ((144657/500000),(714963/1000000)), ((19681/31250),(220/251)), ((37611/50000),1), ((124229/1000000),(433283/1000000)), ((61873/500000),(100833/200000)), ((182557/250000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(208953/500000)), ((291047/500000),(220/251)), ((66133/125000),(220/251)), ((446507/1000000),(220/251)), ((23343/55000),(220/251)), ((58903/250000),(735587/1000000)), ((43301/200000),(629477/1000000)), ((73903/500000),(22987/31250)), ((258709/500000),(220/251)), ((10962/15625),1), ((31/251),(228527/500000)), ((31/251),(260199/500000)), ((611627/1000000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(66133/125000)⟩, ⟨0,11,false,(228527/500000)⟩, ⟨1,1,false,(244561/500000)⟩, ⟨1,2,true,(255439/500000)⟩, ⟨2,1,false,(210071/500000)⟩, ⟨2,2,true,(289929/500000)⟩, ⟨3,1,false,(208953/500000)⟩, ⟨3,2,true,(291047/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(208953/500000)), ((291047/500000),(220/251)), ((6707/12500),(220/251)), ((4291/8000),(220/251)), ((45091/100000),(220/251)), ((58903/250000),(735587/1000000)), ((43301/200000),(616777/1000000)), ((73903/500000),(22987/31250)), ((258709/500000),(220/251)), ((149417/200000),1), ((31/251),(228527/500000)), ((31/251),(15881/31250)), ((330759/500000),1)]
def cutGroup1 : List Cut := [⟨4,5,true,(45091/100000)⟩, ⟨5,3,true,(6707/12500)⟩, ⟨6,4,true,(456483/1000000)⟩, ⟨7,10,true,(149417/200000)⟩, ⟨8,4,true,(4291/8000)⟩, ⟨9,13,true,(330759/500000)⟩, ⟨10,7,false,(616777/1000000)⟩, ⟨10,12,false,(15881/31250)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(31657/55000)), ((31/251),(208953/500000)), ((291047/500000),(220/251)), ((6707/12500),(220/251)), ((4291/8000),(220/251)), ((45091/100000),(220/251)), ((89057/250000),(146433/200000)), ((43301/200000),(567021/1000000)), ((7813/31250),(90181/125000)), ((565323/1000000),(220/251)), ((149417/200000),1), ((31/251),(228527/500000)), ((31/251),(15881/31250)), ((330759/500000),1)]
def cutGroup2 : List Cut := [⟨11,7,false,(567021/1000000)⟩, ⟨12,6,true,(272151/1000000)⟩, ⟨13,8,false,(723373/1000000)⟩, ⟨14,6,false,(146433/200000)⟩, ⟨15,8,false,(90181/125000)⟩, ⟨16,6,true,(89057/250000)⟩, ⟨17,8,true,(7813/31250)⟩, ⟨18,9,true,(565323/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(31657/55000)), ((31/251),(208953/500000)), ((291047/500000),(220/251)), ((6707/12500),(213181/250000)), ((6707/12500),(220/251)), ((6707/12500),(220/251)), ((89223/200000),(140751/200000)), ((43301/200000),(100511/200000)), ((7813/31250),(90181/125000)), ((565323/1000000),(220/251)), ((149417/200000),1), ((31/251),(228527/500000)), ((31/251),(15881/31250)), ((715237/1000000),1)]
def cutGroup3 : List Cut := [⟨19,6,true,(89223/200000)⟩, ⟨19,7,false,(100511/200000)⟩, ⟨20,6,false,(140751/200000)⟩, ⟨21,5,true,(6707/12500)⟩, ⟨22,4,true,(6707/12500)⟩, ⟨23,3,false,(213181/250000)⟩, ⟨9,13,true,(175947/250000)⟩, ⟨24,13,true,(715237/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(31657/55000)), ((31/251),(208953/500000)), ((291047/500000),(872467/1000000)), ((6707/12500),(213181/250000)), ((6707/12500),(220/251)), ((6707/12500),(220/251)), ((113777/250000),(140751/200000)), ((43301/200000),(458409/1000000)), ((71841/250000),(143671/200000)), ((15739/25000),(220/251)), ((149417/200000),1), ((31/251),(228527/500000)), ((31/251),(15881/31250)), ((179593/250000),1)]
def cutGroup4 : List Cut := [⟨25,13,true,(179593/250000)⟩, ⟨13,8,false,(143671/200000)⟩, ⟨17,8,true,(263303/1000000)⟩, ⟨18,9,true,(15739/25000)⟩, ⟨26,8,true,(71841/250000)⟩, ⟨19,6,true,(113777/250000)⟩, ⟨19,7,false,(458409/1000000)⟩, ⟨27,2,false,(872467/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((12419/100000),(573623/1000000)), ((123729/1000000),(208953/500000)), ((291047/500000),(872467/1000000)), ((6707/12500),(213181/250000)), ((6707/12500),(872467/1000000)), ((6707/12500),(218957/250000)), ((113777/250000),(140751/200000)), ((43301/200000),(458409/1000000)), ((71841/250000),(143671/200000)), ((15739/25000),(220/251)), ((149417/200000),1), ((31/251),(433283/1000000)), ((123617/1000000),(15881/31250)), ((179593/250000),1)]
def cutGroup5 : List Cut := [⟨28,4,false,(872467/1000000)⟩, ⟨29,5,false,(218957/250000)⟩, ⟨30,12,true,(123617/1000000)⟩, ⟨31,1,true,(123617/1000000)⟩, ⟨32,0,false,(573623/1000000)⟩, ⟨33,0,true,(12419/100000)⟩, ⟨34,1,true,(123729/1000000)⟩, ⟨0,11,false,(433283/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((12419/100000),(573623/1000000)), ((123729/1000000),(206939/500000)), ((291159/500000),(109043/125000)), ((67171/125000),(213181/250000)), ((6707/12500),(872467/1000000)), ((6707/12500),(218957/250000)), ((113777/250000),(140751/200000)), ((43301/200000),(458409/1000000)), ((71841/250000),(143671/200000)), ((15739/25000),(220/251)), ((37611/50000),1), ((124209/1000000),(433283/1000000)), ((123729/1000000),(15881/31250)), ((179593/250000),1)]
def cutGroup6 : List Cut := [⟨35,12,true,(123729/1000000)⟩, ⟨36,11,true,(124209/1000000)⟩, ⟨2,1,false,(208057/500000)⟩, ⟨3,1,false,(206939/500000)⟩, ⟨3,2,true,(291159/500000)⟩, ⟨5,3,true,(67171/125000)⟩, ⟨7,2,false,(109043/125000)⟩, ⟨7,10,true,(37611/50000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((12419/100000),(573623/1000000)), ((123729/1000000),(206939/500000)), ((291159/500000),(109043/125000)), ((67171/125000),(852603/1000000)), ((540459/1000000),(872467/1000000)), ((6707/12500),(875791/1000000)), ((113777/250000),(140751/200000)), ((43301/200000),(458409/1000000)), ((144657/500000),(714963/1000000)), ((19681/31250),(220/251)), ((37611/50000),1), ((124209/1000000),(433283/1000000)), ((123729/1000000),(100833/200000)), ((182557/250000),1)]
def cutGroup7 : List Cut := [⟨8,4,true,(540459/1000000)⟩, ⟨23,3,false,(852603/1000000)⟩, ⟨37,5,false,(875791/1000000)⟩, ⟨10,12,false,(100833/200000)⟩, ⟨25,13,true,(182557/250000)⟩, ⟨13,8,false,(714963/1000000)⟩, ⟨18,9,true,(19681/31250)⟩, ⟨26,8,true,(144657/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((124229/1000000),(573623/1000000)), ((123729/1000000),(206939/500000)), ((291159/500000),(109043/125000)), ((67171/125000),(852603/1000000)), ((540459/1000000),(109043/125000)), ((67171/125000),(875791/1000000)), ((228017/500000),(699377/1000000)), ((108599/500000),(114557/250000)), ((144657/500000),(714963/1000000)), ((19681/31250),(220/251)), ((37611/50000),1), ((124229/1000000),(433283/1000000)), ((123729/1000000),(100833/200000)), ((182557/250000),1)]
def cutGroup8 : List Cut := [⟨38,7,true,(108599/500000)⟩, ⟨19,6,true,(228017/500000)⟩, ⟨19,7,false,(114557/250000)⟩, ⟨20,6,false,(699377/1000000)⟩, ⟨21,5,true,(67171/125000)⟩, ⟨39,4,false,(109043/125000)⟩, ⟨40,0,true,(124229/1000000)⟩, ⟨41,11,true,(124229/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨27,2,false,(872319/1000000)⟩, ⟨28,4,false,(872319/1000000)⟩, ⟨29,5,false,(875767/1000000)⟩, ⟨30,12,true,(61873/500000)⟩, ⟨31,1,true,(61873/500000)⟩, ⟨32,0,false,(573551/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state67, e.Holds (areaVars W)) :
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
    (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hCPS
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
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  exact coordinate_bounds p hbox hs hstate67


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (7,8,1) false, Bracket.fact (5,6,2) false, Bracket.fact (6,8,9) true, Bracket.fact (7,8,5) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (6,0,4) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (3,6,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (3,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((49294735873/1000000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-49671620163/250000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-334846871/3906250000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-20721775293/250000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-47784371317/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-28136689813/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-37892003197/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-82630072809/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1215231671/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((12224797643/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (6,0,4) false) :: (Bracket.fact (2,6,8) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .central false, .hull 4, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht10 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,3,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,3,7) false) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,3,7) false hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (3,1,9)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((42155301333/62500000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (9,3,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨158, false, (823020999341/1000000000000)⟩, ⟨145, false, (57829/125000)⟩, ⟨139, false, (42155301333/62500000000)⟩, ⟨359, false, (748573/1000000)⟩, ⟨135, false, (872319/1000000)⟩, ⟨129, false, (492948375129/1000000000000)⟩, ⟨258, false, (824486160723/1000000000000)⟩, ⟨125, false, (815365499247/1000000000000)⟩, ⟨248, false, (159560157749/250000000000)⟩, ⟨235, false, (748573/1000000)⟩, ⟨234, false, (638235585519/1000000000000)⟩, ⟨89, false, (875771/1000000)⟩, ⟨58, false, (875771/1000000)⟩, ⟨48, false, (364187/500000)⟩, ⟨35, false, (872319/1000000)⟩, ⟨25, false, (676817293991/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (47332561353/500000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (14553520997/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67171/125000)⟩, ⟨345, true, (127681/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (28136689813/250000000000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (43459278923/125000000000)⟩, ⟨249, true, (63103765051/200000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (67171/125000)⟩, ⟨245, true, (195253828077/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (192387867/1953125000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (823020999341/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((823020999341/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (57829/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((57829/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (42155301333/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((42155301333/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (748573/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((748573/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (872319/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((872319/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (492948375129/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((492948375129/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (824486160723/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((824486160723/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (815365499247/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((815365499247/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (159560157749/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((159560157749/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (748573/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((748573/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (638235585519/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((638235585519/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (875771/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((875771/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (875771/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((875771/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (364187/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((364187/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (872319/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((872319/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (676817293991/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((676817293991/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (47332561353/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-47332561353/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (14553520997/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-14553520997/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (67171/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-67171/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (127681/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-127681/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,6) false (28136689813/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
              [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-28136689813/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (43459278923/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-43459278923/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (63103765051/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-63103765051/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (67171/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-67171/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (195253828077/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-195253828077/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (192387867/1953125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-192387867/1953125000))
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
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 8 3 5 6 9
def clause : Clause := [[(1,[356, 89]), (-1,[569, 38]), (-1,[369, 58]), (-1,[359, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 6 0 4 5 8
def clause : Clause := [[(-1,[45, 268]), (-1,[458, 26]), (-1,[58, 246]), (1,[48, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (1,[146, 235]), (-1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 7 0 5 6 8
def clause : Clause := [[(-1,[56, 378]), (1,[568, 37]), (-1,[68, 357]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 5 8 0 4 1 7
def clause : Clause := [[(-1,[14, 578]), (-1,[147, 58]), (-1,[17, 458]), (1,[47, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (-1,[124, 347]), (1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨1,0,2,3,9⟩
def clause : Clause := [[(-1,[12, 139]), (1,[13, 129]), (-1,[19, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 0 5 2 3 1 7
def clause : Clause := [[(-1,[123, 57]), (-1,[137, 25]), (1,[127, 35]), (-1,[237, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(1,[356, 78]), (-1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (1,[135, 247]), (-1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 1 9 0 3 5 6
def clause : Clause := [[(1,[35, 169]), (-1,[356, 19]), (-1,[56, 139]), (-1,[36, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [[(-1,[25, 468]), (1,[258, 46]), (-1,[58, 246]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨0,3,5,1,8⟩
def clause : Clause := [[(1,[35, 18]), (-1,[13, 58]), (-1,[38, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (1,[135, 279]), (-1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (-1,[569, 123]), (1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    signed_clause hs C36.terms (by simpa [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C37.terms (by simpa [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C38.terms (by
      have h := p.upper_area.1
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have h := p.upper_area.2
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [68, 62, 48], ⟨25, true, (142251/500000)⟩⟩, ⟨.polynomial 1, [15, 63, 40], ⟨37, false, (686319/1000000)⟩⟩, ⟨.polynomial 2, [73, 66, 72, 69, 17], ⟨13, true, (108139/1000000)⟩⟩, ⟨.polynomial 3, [74, 64, 2, 69, 17], ⟨28, true, (326/3125)⟩⟩, ⟨.polynomial 4, [71, 62, 70, 67, 16], ⟨36, true, (25831/250000)⟩⟩, ⟨.polynomial 5, [76, 43, 72, 60, 14], ⟨38, true, (48887/500000)⟩⟩, ⟨.polynomial 6, [49, 37, 47, 42, 8], ⟨346, true, (114227/1000000)⟩⟩, ⟨.polynomial 7, [61, 31, 60, 33, 8], ⟨247, true, (73637/500000)⟩⟩]
def state0 : List Endpoint := [⟨247, true, (73637/500000)⟩, ⟨346, true, (114227/1000000)⟩, ⟨38, true, (48887/500000)⟩, ⟨36, true, (25831/250000)⟩, ⟨28, true, (326/3125)⟩, ⟨13, true, (108139/1000000)⟩, ⟨37, false, (686319/1000000)⟩, ⟨25, true, (142251/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [75, 56, 70, 65, 23], ⟨357, true, (133697/1000000)⟩⟩, ⟨.polynomial 9, [71, 56, 70, 57, 24], ⟨578, true, (133697/1000000)⟩⟩, ⟨.polynomial 10, [80, 33, 69, 63, 15], ⟨14, true, (4757/40000)⟩⟩, ⟨.polynomial 11, [8, 31, 70, 51, 13], ⟨15, true, (110601/1000000)⟩⟩, ⟨.polynomial 12, [65, 33, 61, 36, 13], ⟨127, true, (88957/500000)⟩⟩, ⟨.polynomial 13, [56, 33, 47, 41, 17], ⟨149, true, (36631/250000)⟩⟩, ⟨.polynomial 14, [8, 39, 75, 56, 27], ⟨358, true, (20219/200000)⟩⟩, ⟨.polynomial 15, [33, 9, 46, 76, 52, 73, 26], ⟨356, true, (134473/1000000)⟩⟩]
def state1 : List Endpoint := [⟨356, true, (134473/1000000)⟩, ⟨358, true, (20219/200000)⟩, ⟨149, true, (36631/250000)⟩, ⟨127, true, (88957/500000)⟩, ⟨15, true, (110601/1000000)⟩, ⟨14, true, (4757/40000)⟩, ⟨578, true, (133697/1000000)⟩, ⟨357, true, (133697/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [52, 8, 49, 69, 51, 68, 26], ⟨167, true, (2194/15625)⟩⟩, ⟨.polynomial 17, [53, 67, 48, 70, 51, 69, 27], ⟨169, true, (41233/250000)⟩⟩, ⟨.polynomial 18, [83, 63, 43, 87, 79, 70, 31], ⟨256, true, (34027/250000)⟩⟩, ⟨.polynomial 19, [72, 3, 65, 63, 71, 59, 28], ⟨146, true, (201949/1000000)⟩⟩, ⟨.polynomial 20, [83, 50, 78, 11, 81, 53, 18], ⟨568, true, (149963/1000000)⟩⟩, ⟨.polynomial 21, [20, 45, 69, 10, 83, 74, 22], ⟨27, true, (94561/500000)⟩⟩, ⟨.polynomial 22, [85, 46, 41, 11, 84, 2, 23], ⟨67, true, (30147/250000)⟩⟩, ⟨.polynomial 23, [94, 50, 90, 75, 22, 16, 32], ⟨46, true, (141393/1000000)⟩⟩]
def state2 : List Endpoint := [⟨46, true, (141393/1000000)⟩, ⟨67, true, (30147/250000)⟩, ⟨27, true, (94561/500000)⟩, ⟨568, true, (149963/1000000)⟩, ⟨146, true, (201949/1000000)⟩, ⟨256, true, (34027/250000)⟩, ⟨169, true, (41233/250000)⟩, ⟨167, true, (2194/15625)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [13, 14, 48, 85, 84, 49, 24], ⟨47, true, (13531/125000)⟩⟩, ⟨.polynomial 25, [3, 87, 73], ⟨25, true, (187561/500000)⟩⟩, ⟨.polynomial 26, [1, 88, 52], ⟨45, true, (36781/125000)⟩⟩, ⟨.polynomial 27, [3, 85, 49], ⟨48, true, (327393/1000000)⟩⟩, ⟨.polynomial 28, [90, 5, 47], ⟨56, true, (76647/250000)⟩⟩, ⟨.polynomial 29, [85, 81, 22], ⟨234, true, (300227/1000000)⟩⟩, ⟨.polynomial 30, [86, 11, 14], ⟨235, true, (363581/1000000)⟩⟩, ⟨.polynomial 31, [79, 18, 52], ⟨125, true, (181957/500000)⟩⟩]
def state3 : List Endpoint := [⟨125, true, (181957/500000)⟩, ⟨235, true, (363581/1000000)⟩, ⟨234, true, (300227/1000000)⟩, ⟨56, true, (76647/250000)⟩, ⟨48, true, (327393/1000000)⟩, ⟨45, true, (36781/125000)⟩, ⟨25, true, (187561/500000)⟩, ⟨47, true, (13531/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨125, true, (181957/500000)⟩, ⟨235, true, (363581/1000000)⟩, ⟨234, true, (300227/1000000)⟩, ⟨56, true, (76647/250000)⟩, ⟨48, true, (327393/1000000)⟩, ⟨45, true, (36781/125000)⟩, ⟨25, true, (187561/500000)⟩, ⟨46, true, (141393/1000000)⟩, ⟨67, true, (30147/250000)⟩, ⟨27, true, (94561/500000)⟩, ⟨568, true, (149963/1000000)⟩, ⟨256, true, (34027/250000)⟩, ⟨169, true, (41233/250000)⟩, ⟨167, true, (2194/15625)⟩, ⟨356, true, (134473/1000000)⟩, ⟨358, true, (20219/200000)⟩, ⟨149, true, (36631/250000)⟩, ⟨127, true, (88957/500000)⟩, ⟨15, true, (110601/1000000)⟩, ⟨14, true, (4757/40000)⟩, ⟨357, true, (133697/1000000)⟩, ⟨346, true, (114227/1000000)⟩, ⟨36, true, (25831/250000)⟩, ⟨28, true, (326/3125)⟩, ⟨158, false, (823020999341/1000000000000)⟩, ⟨145, false, (57829/125000)⟩, ⟨139, false, (42155301333/62500000000)⟩, ⟨359, false, (748573/1000000)⟩, ⟨135, false, (872319/1000000)⟩, ⟨129, false, (492948375129/1000000000000)⟩, ⟨258, false, (824486160723/1000000000000)⟩, ⟨125, false, (815365499247/1000000000000)⟩, ⟨248, false, (159560157749/250000000000)⟩, ⟨235, false, (748573/1000000)⟩, ⟨234, false, (638235585519/1000000000000)⟩, ⟨58, false, (875771/1000000)⟩, ⟨35, false, (872319/1000000)⟩, ⟨25, false, (676817293991/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67171/125000)⟩, ⟨345, true, (127681/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (67171/125000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 27, 28, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 46, 47, 48, 49, 52, 53, 56, 57, 58, 60, 61, 63, 64, 65, 68, 72, 74, 75, 76, 77, 80, 83, 84, 85, 87, 90, 91, 93, 94, 99, 102, 103] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [11, 55, 10], ⟨258, true, (379071/1000000)⟩⟩, ⟨.polynomial 33, [21, 47, 40], ⟨359, true, (319697/1000000)⟩⟩, ⟨.polynomial 34, [52, 51, 15], ⟨137, true, (20401/62500)⟩⟩, ⟨.polynomial 35, [53, 50, 15], ⟨139, true, (87733/250000)⟩⟩, ⟨.polynomial 36, [6], ⟨123, true, (300227/1000000)⟩⟩, ⟨.polynomial 37, [23], ⟨13, true, (110601/1000000)⟩⟩, ⟨.polynomial 38, [51], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 39, [58], ⟨345, false, (153/500)⟩⟩]
def state4 : List Endpoint := [⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (110601/1000000)⟩, ⟨123, true, (300227/1000000)⟩, ⟨139, true, (87733/250000)⟩, ⟨137, true, (20401/62500)⟩, ⟨359, true, (319697/1000000)⟩, ⟨258, true, (379071/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [45, 64, 72, 17, 75, 44], ⟨37, false, (309907/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [46, 65, 73, 18, 32, 44], ⟨78, false, (310381/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [47, 66, 74, 19, 75, 11], ⟨357, true, (145319/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [48, 67, 75, 20, 5, 6, 39], ⟨137, false, (288071/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [49, 68, 76, 21, 16, 69, 55], ⟨478, true, (30153/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [50, 69, 77, 22, 76, 12], ⟨578, true, (18431/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [50, 28, 17, 36, 76, 10, 54], ⟨169, true, (183653/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [6, 64, 23, 37, 19, 67, 2], ⟨468, true, (137799/1000000)⟩⟩]
def state5 : List Endpoint := [⟨468, true, (137799/1000000)⟩, ⟨169, true, (183653/1000000)⟩, ⟨578, true, (18431/125000)⟩, ⟨478, true, (30153/200000)⟩, ⟨137, false, (288071/500000)⟩, ⟨357, true, (145319/1000000)⟩, ⟨78, false, (310381/500000)⟩, ⟨37, false, (309907/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [7, 65, 24, 38, 79, 31, 2], ⟨568, true, (24723/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [52, 0, 78, 20, 84, 18, 77], ⟨236, true, (121733/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [52, 39, 76, 0, 84, 12, 37], ⟨16, true, (100509/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [53, 40, 77, 1, 19, 70, 64], ⟨156, true, (88667/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [54, 41, 78, 2, 37, 17, 62], ⟨167, true, (142209/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [53, 5, 76, 79, 27, 26, 84], ⟨56, true, (184979/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [54, 6, 77, 80, 78, 66, 8], ⟨567, true, (100933/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [54, 64, 40, 79, 25, 77, 76], ⟨347, true, (19409/100000)⟩⟩]
def state6 : List Endpoint := [⟨347, true, (19409/100000)⟩, ⟨567, true, (100933/1000000)⟩, ⟨56, true, (184979/500000)⟩, ⟨167, true, (142209/1000000)⟩, ⟨156, true, (88667/250000)⟩, ⟨16, true, (100509/1000000)⟩, ⟨236, true, (121733/1000000)⟩, ⟨568, true, (24723/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [52, 4, 74, 38, 19, 24], ⟨126, true, (5027/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [53, 66, 22, 14, 92, 31, 91], ⟨27, true, (24821/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [53, 65, 72, 15, 20, 44, 88], ⟨17, true, (97373/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [15, 6, 76, 77, 80, 3], ⟨346, true, (11807/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [16, 7, 77, 78, 82, 73, 72], ⟨456, true, (2056/15625)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [55, 14, 76, 79, 80, 27], ⟨356, true, (139771/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [55, 71, 72, 74, 37, 8, 11], ⟨67, true, (162893/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [56, 72, 73, 75, 89, 42, 6], ⟨267, true, (28827/250000)⟩⟩]
def state7 : List Endpoint := [⟨267, true, (28827/250000)⟩, ⟨67, true, (162893/1000000)⟩, ⟨356, true, (139771/1000000)⟩, ⟨456, true, (2056/15625)⟩, ⟨346, true, (11807/100000)⟩, ⟨17, true, (97373/1000000)⟩, ⟨27, true, (24821/125000)⟩, ⟨126, true, (5027/31250)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨267, true, (28827/250000)⟩, ⟨67, true, (162893/1000000)⟩, ⟨356, true, (139771/1000000)⟩, ⟨456, true, (2056/15625)⟩, ⟨346, true, (11807/100000)⟩, ⟨17, true, (97373/1000000)⟩, ⟨27, true, (24821/125000)⟩, ⟨347, true, (19409/100000)⟩, ⟨567, true, (100933/1000000)⟩, ⟨56, true, (184979/500000)⟩, ⟨167, true, (142209/1000000)⟩, ⟨236, true, (121733/1000000)⟩, ⟨568, true, (24723/125000)⟩, ⟨468, true, (137799/1000000)⟩, ⟨169, true, (183653/1000000)⟩, ⟨357, true, (145319/1000000)⟩, ⟨78, false, (310381/500000)⟩, ⟨37, false, (309907/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (300227/1000000)⟩, ⟨256, true, (34027/250000)⟩, ⟨358, true, (20219/200000)⟩, ⟨149, true, (36631/250000)⟩, ⟨15, true, (110601/1000000)⟩, ⟨158, false, (823020999341/1000000000000)⟩, ⟨145, false, (57829/125000)⟩, ⟨139, false, (42155301333/62500000000)⟩, ⟨359, false, (748573/1000000)⟩, ⟨135, false, (872319/1000000)⟩, ⟨129, false, (492948375129/1000000000000)⟩, ⟨258, false, (824486160723/1000000000000)⟩, ⟨125, false, (815365499247/1000000000000)⟩, ⟨248, false, (159560157749/250000000000)⟩, ⟨235, false, (748573/1000000)⟩, ⟨234, false, (638235585519/1000000000000)⟩, ⟨58, false, (875771/1000000)⟩, ⟨35, false, (872319/1000000)⟩, ⟨25, false, (676817293991/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67171/125000)⟩, ⟨345, true, (127681/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (67171/125000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 14, 15, 16, 17, 21, 22, 23, 24, 25, 27, 43, 47, 48, 50, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 0, [6, 63, 56], ⟨25, true, (48071/125000)⟩⟩, ⟨.polynomial 40, [37, 10, 61], ⟨568, false, (412813/1000000)⟩⟩, ⟨.polynomial 41, [13, 59, 6], ⟨234, true, (332803/1000000)⟩⟩, ⟨.polynomial 42, [14, 24, 5], ⟨235, true, (99403/250000)⟩⟩, ⟨.polynomial 43, [15, 4, 53], ⟨237, true, (330041/1000000)⟩⟩, ⟨.polynomial 44, [26, 60, 17], ⟨258, true, (106723/250000)⟩⟩, ⟨.polynomial 45, [21, 52, 46], ⟨359, true, (331319/1000000)⟩⟩, ⟨.polynomial 46, [57, 56, 17], ⟨137, true, (328209/1000000)⟩⟩]
def state8 : List Endpoint := [⟨137, true, (328209/1000000)⟩, ⟨359, true, (331319/1000000)⟩, ⟨258, true, (106723/250000)⟩, ⟨237, true, (330041/1000000)⟩, ⟨235, true, (99403/250000)⟩, ⟨234, true, (332803/1000000)⟩, ⟨568, false, (412813/1000000)⟩, ⟨25, true, (48071/125000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [58, 55, 22], ⟨139, true, (369653/1000000)⟩⟩, ⟨.polynomial 5, [75, 31, 73, 68, 43], ⟨38, true, (98779/1000000)⟩⟩, ⟨.polynomial 48, [30, 32, 69, 61, 44], ⟨138, true, (25353/200000)⟩⟩, ⟨.polynomial 49, [65, 0, 63, 62, 30], ⟨358, true, (22393/200000)⟩⟩, ⟨.polynomial 50, [63, 59, 5, 62, 39], ⟨356, true, (70687/500000)⟩⟩, ⟨.polynomial 51, [10, 58, 71, 67, 32], ⟨245, true, (27993/125000)⟩⟩, ⟨.polynomial 52, [11, 56, 72, 21, 33], ⟨247, true, (2931/15625)⟩⟩, ⟨.polynomial 8, [79, 71, 78, 11, 53], ⟨357, true, (37499/250000)⟩⟩]
def state9 : List Endpoint := [⟨357, true, (37499/250000)⟩, ⟨247, true, (2931/15625)⟩, ⟨245, true, (27993/125000)⟩, ⟨356, true, (70687/500000)⟩, ⟨358, true, (22393/200000)⟩, ⟨138, true, (25353/200000)⟩, ⟨38, true, (98779/1000000)⟩, ⟨139, true, (369653/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 9, [79, 10, 78, 72, 54], ⟨578, true, (154019/1000000)⟩⟩, ⟨.polynomial 53, [41, 1, 80, 68, 54], ⟨157, true, (46503/500000)⟩⟩, ⟨.polynomial 54, [83, 9, 79, 38, 48], ⟨13, true, (6319/50000)⟩⟩, ⟨.polynomial 10, [84, 42, 80, 77, 49], ⟨14, true, (129023/1000000)⟩⟩, ⟨.polynomial 11, [1, 61, 81, 71, 47], ⟨15, true, (28279/250000)⟩⟩, ⟨.polynomial 13, [74, 62, 12, 66, 50], ⟨149, true, (87759/500000)⟩⟩, ⟨.polynomial 55, [31, 70, 82, 9, 20], ⟨36, true, (57597/500000)⟩⟩, ⟨.polynomial 56, [43, 86, 15, 22, 18, 2, 60], ⟨127, true, (109749/500000)⟩⟩]
def state10 : List Endpoint := [⟨127, true, (109749/500000)⟩, ⟨36, true, (57597/500000)⟩, ⟨149, true, (87759/500000)⟩, ⟨15, true, (28279/250000)⟩, ⟨14, true, (129023/1000000)⟩, ⟨13, true, (6319/50000)⟩, ⟨157, true, (46503/500000)⟩, ⟨578, true, (154019/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [32, 14, 73, 86, 8, 84, 40], ⟨356, true, (17813/125000)⟩⟩, ⟨.polynomial 16, [75, 10, 74, 83, 17, 82, 60], ⟨167, true, (7673/50000)⟩⟩, ⟨.polynomial 58, [80, 2, 71, 21, 79, 82, 55], ⟨247, true, (194977/1000000)⟩⟩, ⟨.polynomial 59, [13, 77, 30, 47, 84, 78, 46], ⟨256, true, (34639/200000)⟩⟩, ⟨.polynomial 21, [27, 70, 84, 8, 91, 86, 54], ⟨27, true, (211267/1000000)⟩⟩, ⟨.polynomial 23, [95, 32, 93, 86, 28, 33, 63], ⟨46, true, (20403/125000)⟩⟩, ⟨.polynomial 24, [10, 13, 72, 92, 35, 73, 55], ⟨47, true, (113569/1000000)⟩⟩, ⟨.polynomial 60, [6, 92, 40, 22, 8, 72, 68], ⟨169, true, (92123/500000)⟩⟩]
def state11 : List Endpoint := [⟨169, true, (92123/500000)⟩, ⟨47, true, (113569/1000000)⟩, ⟨46, true, (20403/125000)⟩, ⟨27, true, (211267/1000000)⟩, ⟨256, true, (34639/200000)⟩, ⟨247, true, (194977/1000000)⟩, ⟨167, true, (7673/50000)⟩, ⟨356, true, (17813/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨169, true, (92123/500000)⟩, ⟨47, true, (113569/1000000)⟩, ⟨46, true, (20403/125000)⟩, ⟨27, true, (211267/1000000)⟩, ⟨256, true, (34639/200000)⟩, ⟨247, true, (194977/1000000)⟩, ⟨167, true, (7673/50000)⟩, ⟨356, true, (17813/125000)⟩, ⟨127, true, (109749/500000)⟩, ⟨36, true, (57597/500000)⟩, ⟨149, true, (87759/500000)⟩, ⟨15, true, (28279/250000)⟩, ⟨13, true, (6319/50000)⟩, ⟨157, true, (46503/500000)⟩, ⟨358, true, (22393/200000)⟩, ⟨38, true, (98779/1000000)⟩, ⟨235, true, (99403/250000)⟩, ⟨234, true, (332803/1000000)⟩, ⟨25, true, (48071/125000)⟩, ⟨67, true, (162893/1000000)⟩, ⟨567, true, (100933/1000000)⟩, ⟨56, true, (184979/500000)⟩, ⟨236, true, (121733/1000000)⟩, ⟨568, true, (24723/125000)⟩, ⟨468, true, (137799/1000000)⟩, ⟨37, false, (309907/500000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (823020999341/1000000000000)⟩, ⟨145, false, (57829/125000)⟩, ⟨139, false, (42155301333/62500000000)⟩, ⟨359, false, (748573/1000000)⟩, ⟨135, false, (872319/1000000)⟩, ⟨129, false, (492948375129/1000000000000)⟩, ⟨258, false, (824486160723/1000000000000)⟩, ⟨125, false, (815365499247/1000000000000)⟩, ⟨248, false, (159560157749/250000000000)⟩, ⟨235, false, (748573/1000000)⟩, ⟨234, false, (638235585519/1000000000000)⟩, ⟨58, false, (875771/1000000)⟩, ⟨35, false, (872319/1000000)⟩, ⟨25, false, (676817293991/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67171/125000)⟩, ⟨345, true, (127681/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (67171/125000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 20, 22, 28, 29, 31, 33, 40, 41, 43, 44, 45, 49, 50, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 61, [14, 19, 62, 50, 15, 20, 39], ⟨678, true, (53163/500000)⟩⟩, ⟨.polynomial 62, [67, 24, 17, 61, 19, 50, 40], ⟨268, true, (26119/250000)⟩⟩, ⟨.polynomial 25, [5, 65, 58], ⟨25, true, (397267/1000000)⟩⟩, ⟨.polynomial 63, [12, 22, 53], ⟨37, true, (371087/1000000)⟩⟩, ⟨.polynomial 26, [5, 67, 50], ⟨45, true, (299569/1000000)⟩⟩, ⟨.polynomial 27, [7, 65, 29], ⟨48, true, (394023/1000000)⟩⟩, ⟨.polynomial 64, [25, 66, 5], ⟨78, true, (362219/1000000)⟩⟩, ⟨.polynomial 30, [29, 11, 14], ⟨235, true, (54679/125000)⟩⟩]
def state12 : List Endpoint := [⟨235, true, (54679/125000)⟩, ⟨78, true, (362219/1000000)⟩, ⟨48, true, (394023/1000000)⟩, ⟨45, true, (299569/1000000)⟩, ⟨37, true, (371087/1000000)⟩, ⟨25, true, (397267/1000000)⟩, ⟨268, true, (26119/250000)⟩, ⟨678, true, (53163/500000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 65, [65, 6, 32], ⟨248, true, (13411/40000)⟩⟩, ⟨.polynomial 32, [13, 7, 32], ⟨258, true, (95091/200000)⟩⟩, ⟨.polynomial 34, [61, 60, 16], ⟨137, true, (16973/50000)⟩⟩, ⟨.polynomial 35, [62, 59, 11], ⟨139, true, (185123/500000)⟩⟩, ⟨.polynomial 66, [58, 56, 25], ⟨145, true, (139503/500000)⟩⟩, ⟨.polynomial 36, [30], ⟨123, true, (332803/1000000)⟩⟩, ⟨.polynomial 38, [1], ⟨134, false, (360497/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [55, 71, 78, 18, 79, 7], ⟨357, true, (155467/1000000)⟩⟩]
def state13 : List Endpoint := [⟨357, true, (155467/1000000)⟩, ⟨134, false, (360497/500000)⟩, ⟨123, true, (332803/1000000)⟩, ⟨145, true, (139503/500000)⟩, ⟨139, true, (185123/500000)⟩, ⟨137, true, (16973/50000)⟩, ⟨258, true, (95091/200000)⟩, ⟨248, true, (13411/40000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [56, 72, 79, 19, 28, 2, 47], ⟨137, false, (569497/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [57, 73, 80, 20, 11, 8, 62], ⟨478, true, (167653/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [58, 74, 81, 21, 80, 8], ⟨578, true, (40173/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [58, 26, 40, 28, 80, 7, 62], ⟨169, true, (105291/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [59, 4, 83, 16, 35, 58], ⟨78, false, (61579/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [60, 5, 84, 17, 32, 73], ⟨157, true, (23537/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [47, 72, 41, 31, 17, 77, 68], ⟨456, true, (133109/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [48, 73, 42, 32, 17, 76, 5], ⟨468, true, (152041/1000000)⟩⟩]
def state14 : List Endpoint := [⟨468, true, (152041/1000000)⟩, ⟨456, true, (133109/1000000)⟩, ⟨157, true, (23537/250000)⟩, ⟨78, false, (61579/100000)⟩, ⟨169, true, (105291/500000)⟩, ⟨578, true, (40173/250000)⟩, ⟨478, true, (167653/1000000)⟩, ⟨137, false, (569497/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [49, 74, 43, 33, 86, 38, 5], ⟨568, true, (6511/31250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [63, 0, 85, 46, 91, 17, 84], ⟨236, true, (5183/40000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [61, 2, 24, 83, 23, 21, 88], ⟨56, true, (95079/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [62, 3, 25, 84, 30, 28, 20], ⟨67, true, (86537/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [63, 4, 26, 85, 84, 74, 9], ⟨567, true, (102863/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [63, 7, 37, 85, 46, 84, 83], ⟨347, true, (99047/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [61, 8, 19, 14, 96, 27, 95], ⟨27, true, (52851/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [61, 73, 78, 15, 43, 42, 92], ⟨17, true, (49823/500000)⟩⟩]
def state15 : List Endpoint := [⟨17, true, (49823/500000)⟩, ⟨27, true, (52851/250000)⟩, ⟨347, true, (99047/500000)⟩, ⟨567, true, (102863/1000000)⟩, ⟨67, true, (86537/500000)⟩, ⟨56, true, (95079/250000)⟩, ⟨236, true, (5183/40000)⟩, ⟨568, true, (6511/31250)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [15, 38, 82, 83, 86, 2], ⟨346, true, (60051/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [61, 11, 77, 79, 50, 25, 19], ⟨237, true, (70767/200000)⟩⟩, ⟨.polynomial 0, [3, 97, 90], ⟨25, true, (99351/250000)⟩⟩, ⟨.polynomial 40, [73, 8, 95], ⟨568, false, (80491/200000)⟩⟩, ⟨.polynomial 41, [10, 93, 3], ⟨234, true, (342677/1000000)⟩⟩, ⟨.polynomial 42, [11, 41, 44], ⟨235, true, (222637/500000)⟩⟩, ⟨.polynomial 44, [42, 36, 13], ⟨258, true, (486023/1000000)⟩⟩, ⟨.polynomial 45, [23, 86, 81], ⟨359, true, (341467/1000000)⟩⟩]
def state16 : List Endpoint := [⟨359, true, (341467/1000000)⟩, ⟨258, true, (486023/1000000)⟩, ⟨235, true, (222637/500000)⟩, ⟨234, true, (342677/1000000)⟩, ⟨568, false, (80491/200000)⟩, ⟨25, true, (99351/250000)⟩, ⟨237, true, (70767/200000)⟩, ⟨346, true, (60051/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨359, true, (341467/1000000)⟩, ⟨258, true, (486023/1000000)⟩, ⟨235, true, (222637/500000)⟩, ⟨234, true, (342677/1000000)⟩, ⟨568, false, (80491/200000)⟩, ⟨25, true, (99351/250000)⟩, ⟨237, true, (70767/200000)⟩, ⟨346, true, (60051/500000)⟩, ⟨17, true, (49823/500000)⟩, ⟨567, true, (102863/1000000)⟩, ⟨67, true, (86537/500000)⟩, ⟨56, true, (95079/250000)⟩, ⟨236, true, (5183/40000)⟩, ⟨568, true, (6511/31250)⟩, ⟨468, true, (152041/1000000)⟩, ⟨456, true, (133109/1000000)⟩, ⟨157, true, (23537/250000)⟩, ⟨78, false, (61579/100000)⟩, ⟨169, true, (105291/500000)⟩, ⟨134, false, (360497/500000)⟩, ⟨123, true, (332803/1000000)⟩, ⟨137, true, (16973/50000)⟩, ⟨247, true, (194977/1000000)⟩, ⟨149, true, (87759/500000)⟩, ⟨15, true, (28279/250000)⟩, ⟨358, true, (22393/200000)⟩, ⟨38, true, (98779/1000000)⟩, ⟨37, false, (309907/500000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (823020999341/1000000000000)⟩, ⟨145, false, (57829/125000)⟩, ⟨139, false, (42155301333/62500000000)⟩, ⟨359, false, (748573/1000000)⟩, ⟨135, false, (872319/1000000)⟩, ⟨129, false, (492948375129/1000000000000)⟩, ⟨258, false, (824486160723/1000000000000)⟩, ⟨125, false, (815365499247/1000000000000)⟩, ⟨248, false, (159560157749/250000000000)⟩, ⟨235, false, (748573/1000000)⟩, ⟨234, false, (638235585519/1000000000000)⟩, ⟨58, false, (875771/1000000)⟩, ⟨35, false, (872319/1000000)⟩, ⟨25, false, (676817293991/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67171/125000)⟩, ⟨345, true, (127681/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (67171/125000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 25, 26, 29, 45, 50, 51, 54, 55, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 47, [53, 50, 18], ⟨139, true, (198291/500000)⟩⟩, ⟨.polynomial 67, [49, 47, 17], ⟨145, true, (70037/250000)⟩⟩, ⟨.polynomial 3, [70, 66, 7, 28, 43], ⟨28, true, (118989/1000000)⟩⟩, ⟨.polynomial 5, [71, 28, 69, 64, 41], ⟨38, true, (10013/100000)⟩⟩, ⟨.polynomial 48, [24, 29, 65, 58, 42], ⟨138, true, (135997/1000000)⟩⟩, ⟨.polynomial 49, [62, 0, 60, 59, 24], ⟨358, true, (113601/1000000)⟩⟩, ⟨.polynomial 50, [60, 56, 6, 59, 37], ⟨356, true, (142773/1000000)⟩⟩, ⟨.polynomial 51, [10, 5, 67, 64, 26], ⟨245, true, (28539/125000)⟩⟩]
def state17 : List Endpoint := [⟨245, true, (28539/125000)⟩, ⟨356, true, (142773/1000000)⟩, ⟨358, true, (113601/1000000)⟩, ⟨138, true, (135997/1000000)⟩, ⟨38, true, (10013/100000)⟩, ⟨28, true, (118989/1000000)⟩, ⟨145, true, (70037/250000)⟩, ⟨139, true, (198291/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 8, [74, 66, 73, 10, 50], ⟨357, true, (31309/200000)⟩⟩, ⟨.polynomial 9, [74, 10, 73, 67, 51], ⟨578, true, (5067/31250)⟩⟩, ⟨.polynomial 53, [34, 1, 75, 64, 51], ⟨157, true, (5893/62500)⟩⟩, ⟨.polynomial 54, [78, 10, 74, 31, 45], ⟨13, true, (68803/500000)⟩⟩, ⟨.polynomial 10, [79, 35, 75, 72, 46], ⟨14, true, (134493/1000000)⟩⟩, ⟨.polynomial 11, [1, 58, 76, 67, 44], ⟨15, true, (14333/125000)⟩⟩, ⟨.polynomial 13, [70, 59, 13, 12, 47], ⟨149, true, (184653/1000000)⟩⟩, ⟨.polynomial 55, [26, 66, 77, 8, 19], ⟨36, true, (30219/250000)⟩⟩]
def state18 : List Endpoint := [⟨36, true, (30219/250000)⟩, ⟨149, true, (184653/1000000)⟩, ⟨15, true, (14333/125000)⟩, ⟨14, true, (134493/1000000)⟩, ⟨13, true, (68803/500000)⟩, ⟨157, true, (5893/62500)⟩, ⟨578, true, (5067/31250)⟩, ⟨357, true, (31309/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 56, [36, 81, 37, 21, 22, 2, 57], ⟨127, true, (1479/6250)⟩⟩, ⟨.polynomial 57, [26, 13, 69, 81, 8, 79, 34], ⟨356, true, (145179/1000000)⟩⟩, ⟨.polynomial 16, [71, 40, 70, 78, 39, 77, 57], ⟨167, true, (156177/1000000)⟩⟩, ⟨.polynomial 58, [76, 2, 17, 25, 75, 77, 52], ⟨247, true, (102781/500000)⟩⟩, ⟨.polynomial 59, [12, 73, 35, 40, 79, 74, 39], ⟨256, true, (180409/1000000)⟩⟩, ⟨.polynomial 21, [26, 67, 79, 8, 86, 81, 51], ⟨27, true, (214947/1000000)⟩⟩, ⟨.polynomial 68, [27, 36, 86, 81, 19, 37, 57], ⟨46, true, (6831/40000)⟩⟩, ⟨.polynomial 24, [10, 13, 69, 87, 31, 70, 52], ⟨47, true, (116177/1000000)⟩⟩]
def state19 : List Endpoint := [⟨47, true, (116177/1000000)⟩, ⟨46, true, (6831/40000)⟩, ⟨27, true, (214947/1000000)⟩, ⟨256, true, (180409/1000000)⟩, ⟨247, true, (102781/500000)⟩, ⟨167, true, (156177/1000000)⟩, ⟨356, true, (145179/1000000)⟩, ⟨127, true, (1479/6250)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 61, [18, 34, 88, 76, 20, 33, 65], ⟨678, true, (21667/200000)⟩⟩, ⟨.polynomial 62, [93, 38, 27, 87, 30, 76, 66], ⟨268, true, (28013/250000)⟩⟩, ⟨.polynomial 25, [4, 91, 84], ⟨25, true, (400947/1000000)⟩⟩, ⟨.polynomial 63, [11, 37, 79], ⟨37, true, (7739/20000)⟩⟩, ⟨.polynomial 26, [4, 93, 76], ⟨45, true, (302177/1000000)⟩⟩, ⟨.polynomial 27, [6, 91, 43], ⟨48, true, (51977/125000)⟩⟩, ⟨.polynomial 64, [40, 92, 5], ⟨78, true, (374409/1000000)⟩⟩, ⟨.polynomial 30, [43, 10, 13], ⟨235, true, (455163/1000000)⟩⟩]
def state20 : List Endpoint := [⟨235, true, (455163/1000000)⟩, ⟨78, true, (374409/1000000)⟩, ⟨48, true, (51977/125000)⟩, ⟨45, true, (302177/1000000)⟩, ⟨37, true, (7739/20000)⟩, ⟨25, true, (400947/1000000)⟩, ⟨268, true, (28013/250000)⟩, ⟨678, true, (21667/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 65, [91, 6, 46], ⟨248, true, (357093/1000000)⟩⟩, ⟨.polynomial 32, [12, 7, 46], ⟨258, true, (500813/1000000)⟩⟩, ⟨.polynomial 34, [87, 86, 15], ⟨137, true, (342177/1000000)⟩⟩, ⟨.polynomial 66, [83, 81, 24], ⟨145, true, (8759/31250)⟩⟩, ⟨.polynomial 36, [39], ⟨123, true, (342677/1000000)⟩⟩, ⟨.polynomial 38, [1], ⟨134, false, (22491/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [80, 96, 103, 16, 104, 6], ⟨357, true, (9869/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [81, 97, 104, 17, 27, 2, 72], ⟨137, false, (283299/500000)⟩⟩]
def state21 : List Endpoint := [⟨137, false, (283299/500000)⟩, ⟨357, true, (9869/62500)⟩, ⟨134, false, (22491/31250)⟩, ⟨123, true, (342677/1000000)⟩, ⟨145, true, (8759/31250)⟩, ⟨137, true, (342177/1000000)⟩, ⟨258, true, (500813/1000000)⟩, ⟨248, true, (357093/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨137, false, (283299/500000)⟩, ⟨357, true, (9869/62500)⟩, ⟨134, false, (22491/31250)⟩, ⟨123, true, (342677/1000000)⟩, ⟨137, true, (342177/1000000)⟩, ⟨258, true, (500813/1000000)⟩, ⟨248, true, (357093/1000000)⟩, ⟨235, true, (455163/1000000)⟩, ⟨78, true, (374409/1000000)⟩, ⟨48, true, (51977/125000)⟩, ⟨45, true, (302177/1000000)⟩, ⟨37, true, (7739/20000)⟩, ⟨25, true, (400947/1000000)⟩, ⟨268, true, (28013/250000)⟩, ⟨678, true, (21667/200000)⟩, ⟨47, true, (116177/1000000)⟩, ⟨27, true, (214947/1000000)⟩, ⟨256, true, (180409/1000000)⟩, ⟨247, true, (102781/500000)⟩, ⟨356, true, (145179/1000000)⟩, ⟨127, true, (1479/6250)⟩, ⟨36, true, (30219/250000)⟩, ⟨149, true, (184653/1000000)⟩, ⟨15, true, (14333/125000)⟩, ⟨13, true, (68803/500000)⟩, ⟨358, true, (113601/1000000)⟩, ⟨38, true, (10013/100000)⟩, ⟨139, true, (198291/500000)⟩, ⟨234, true, (342677/1000000)⟩, ⟨237, true, (70767/200000)⟩, ⟨346, true, (60051/500000)⟩, ⟨67, true, (86537/500000)⟩, ⟨56, true, (95079/250000)⟩, ⟨37, false, (309907/500000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (823020999341/1000000000000)⟩, ⟨145, false, (57829/125000)⟩, ⟨139, false, (42155301333/62500000000)⟩, ⟨359, false, (748573/1000000)⟩, ⟨135, false, (872319/1000000)⟩, ⟨129, false, (492948375129/1000000000000)⟩, ⟨258, false, (824486160723/1000000000000)⟩, ⟨125, false, (815365499247/1000000000000)⟩, ⟨248, false, (159560157749/250000000000)⟩, ⟨235, false, (748573/1000000)⟩, ⟨234, false, (638235585519/1000000000000)⟩, ⟨58, false, (875771/1000000)⟩, ⟨35, false, (872319/1000000)⟩, ⟨25, false, (676817293991/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67171/125000)⟩, ⟨345, true, (127681/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (67171/125000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24, 25, 26, 28, 34, 36, 39, 43, 46, 47, 50, 51, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [48, 64, 71, 16, 9, 6, 53], ⟨478, true, (34729/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [49, 65, 72, 17, 71, 6], ⟨578, true, (10261/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [49, 21, 34, 23, 71, 29, 53], ⟨169, true, (56339/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [50, 4, 74, 14, 29, 49], ⟨78, false, (1533/2500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [51, 5, 75, 15, 27, 64], ⟨157, true, (18949/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [38, 63, 36, 26, 15, 68, 59], ⟨456, true, (13407/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [39, 64, 37, 27, 15, 67, 5], ⟨468, true, (39291/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [40, 65, 38, 28, 77, 32, 5], ⟨568, true, (4211/20000)⟩⟩]
def state22 : List Endpoint := [⟨568, true, (4211/20000)⟩, ⟨468, true, (39291/250000)⟩, ⟨456, true, (13407/100000)⟩, ⟨157, true, (18949/200000)⟩, ⟨78, false, (1533/2500)⟩, ⟨169, true, (56339/250000)⟩, ⟨578, true, (10261/62500)⟩, ⟨478, true, (34729/200000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [4, 22, 76, 39, 82, 37, 75], ⟨236, true, (132559/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [54, 39, 74, 0, 29, 13, 61], ⟨167, true, (78169/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [53, 3, 23, 75, 22, 20, 80], ⟨56, true, (47949/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [54, 4, 24, 76, 27, 26, 19], ⟨67, true, (89063/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [55, 5, 25, 77, 76, 66, 10], ⟨567, true, (103371/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [55, 8, 33, 77, 41, 76, 75], ⟨347, true, (6231/31250)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [52, 64, 69, 15, 38, 37, 83], ⟨17, true, (101233/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [15, 5, 73, 74, 77, 1], ⟨346, true, (120929/1000000)⟩⟩]
def state23 : List Endpoint := [⟨346, true, (120929/1000000)⟩, ⟨17, true, (101233/1000000)⟩, ⟨347, true, (6231/31250)⟩, ⟨567, true, (103371/1000000)⟩, ⟨67, true, (89063/500000)⟩, ⟨56, true, (47949/125000)⟩, ⟨167, true, (78169/500000)⟩, ⟨236, true, (132559/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [52, 11, 68, 70, 44, 23, 19], ⟨237, true, (365289/1000000)⟩⟩, ⟨.polynomial 40, [63, 6, 85], ⟨568, false, (399179/1000000)⟩⟩, ⟨.polynomial 41, [9, 83, 2], ⟨234, true, (43311/125000)⟩⟩, ⟨.polynomial 42, [10, 36, 38], ⟨235, true, (458147/1000000)⟩⟩, ⟨.polynomial 44, [37, 33, 12], ⟨258, true, (503011/1000000)⟩⟩, ⟨.polynomial 46, [80, 79, 11], ⟨137, true, (171169/500000)⟩⟩, ⟨.polynomial 47, [81, 78, 19], ⟨139, true, (102839/250000)⟩⟩, ⟨.polynomial 67, [77, 75, 18], ⟨145, true, (56149/200000)⟩⟩]
def state24 : List Endpoint := [⟨145, true, (56149/200000)⟩, ⟨139, true, (102839/250000)⟩, ⟨137, true, (171169/500000)⟩, ⟨258, true, (503011/1000000)⟩, ⟨235, true, (458147/1000000)⟩, ⟨234, true, (43311/125000)⟩, ⟨568, false, (399179/1000000)⟩, ⟨237, true, (365289/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 3, [98, 94, 36, 50, 71], ⟨28, true, (30003/250000)⟩⟩, ⟨.polynomial 5, [99, 50, 97, 92, 69], ⟨38, true, (100333/1000000)⟩⟩, ⟨.polynomial 48, [29, 51, 93, 86, 70], ⟨138, true, (138223/1000000)⟩⟩, ⟨.polynomial 49, [90, 0, 88, 87, 29], ⟨358, true, (114199/1000000)⟩⟩, ⟨.polynomial 51, [9, 4, 94, 91, 30], ⟨245, true, (23049/100000)⟩⟩, ⟨.polynomial 8, [101, 93, 100, 9, 77], ⟨357, true, (79157/500000)⟩⟩, ⟨.polynomial 9, [101, 9, 100, 94, 78], ⟨578, true, (82239/500000)⟩⟩, ⟨.polynomial 53, [54, 1, 102, 91, 78], ⟨157, true, (47399/500000)⟩⟩]
def state25 : List Endpoint := [⟨157, true, (47399/500000)⟩, ⟨578, true, (82239/500000)⟩, ⟨357, true, (79157/500000)⟩, ⟨245, true, (23049/100000)⟩, ⟨358, true, (114199/1000000)⟩, ⟨138, true, (138223/1000000)⟩, ⟨38, true, (100333/1000000)⟩, ⟨28, true, (30003/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨157, true, (47399/500000)⟩, ⟨578, true, (82239/500000)⟩, ⟨357, true, (79157/500000)⟩, ⟨245, true, (23049/100000)⟩, ⟨358, true, (114199/1000000)⟩, ⟨38, true, (100333/1000000)⟩, ⟨28, true, (30003/250000)⟩, ⟨145, true, (56149/200000)⟩, ⟨139, true, (102839/250000)⟩, ⟨137, true, (171169/500000)⟩, ⟨235, true, (458147/1000000)⟩, ⟨234, true, (43311/125000)⟩, ⟨568, false, (399179/1000000)⟩, ⟨237, true, (365289/1000000)⟩, ⟨17, true, (101233/1000000)⟩, ⟨567, true, (103371/1000000)⟩, ⟨67, true, (89063/500000)⟩, ⟨56, true, (47949/125000)⟩, ⟨236, true, (132559/1000000)⟩, ⟨568, true, (4211/20000)⟩, ⟨468, true, (39291/250000)⟩, ⟨456, true, (13407/100000)⟩, ⟨78, false, (1533/2500)⟩, ⟨134, false, (22491/31250)⟩, ⟨123, true, (342677/1000000)⟩, ⟨25, true, (400947/1000000)⟩, ⟨247, true, (102781/500000)⟩, ⟨356, true, (145179/1000000)⟩, ⟨149, true, (184653/1000000)⟩, ⟨37, false, (309907/500000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (823020999341/1000000000000)⟩, ⟨145, false, (57829/125000)⟩, ⟨139, false, (42155301333/62500000000)⟩, ⟨359, false, (748573/1000000)⟩, ⟨135, false, (872319/1000000)⟩, ⟨129, false, (492948375129/1000000000000)⟩, ⟨258, false, (824486160723/1000000000000)⟩, ⟨125, false, (815365499247/1000000000000)⟩, ⟨248, false, (159560157749/250000000000)⟩, ⟨235, false, (748573/1000000)⟩, ⟨234, false, (638235585519/1000000000000)⟩, ⟨58, false, (875771/1000000)⟩, ⟨35, false, (872319/1000000)⟩, ⟨25, false, (676817293991/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67171/125000)⟩, ⟨345, true, (127681/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (67171/125000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 19, 20, 21, 23, 24, 25, 26, 28, 34, 35, 44, 50, 51, 54, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 54, [69, 8, 65, 24, 36], ⟨13, true, (8891/62500)⟩⟩, ⟨.polynomial 10, [70, 29, 66, 63, 37], ⟨14, true, (136217/1000000)⟩⟩, ⟨.polynomial 11, [1, 49, 67, 58, 35], ⟨15, true, (23061/200000)⟩⟩, ⟨.polynomial 13, [61, 50, 11, 10, 38], ⟨149, true, (189679/1000000)⟩⟩, ⟨.polynomial 55, [21, 57, 68, 31, 16], ⟨36, true, (15399/125000)⟩⟩, ⟨.polynomial 56, [29, 72, 14, 30, 18, 2, 48], ⟨127, true, (30271/125000)⟩⟩, ⟨.polynomial 57, [21, 11, 60, 72, 8, 70, 28], ⟨356, true, (73089/500000)⟩⟩, ⟨.polynomial 16, [62, 33, 61, 69, 16, 68, 48], ⟨167, true, (79069/500000)⟩⟩]
def state26 : List Endpoint := [⟨167, true, (79069/500000)⟩, ⟨356, true, (73089/500000)⟩, ⟨127, true, (30271/125000)⟩, ⟨36, true, (15399/125000)⟩, ⟨149, true, (189679/1000000)⟩, ⟨15, true, (23061/200000)⟩, ⟨14, true, (136217/1000000)⟩, ⟨13, true, (8891/62500)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 58, [67, 2, 15, 21, 66, 68, 43], ⟨247, true, (210299/1000000)⟩⟩, ⟨.polynomial 59, [12, 64, 30, 33, 70, 65, 32], ⟨256, true, (36659/200000)⟩⟩, ⟨.polynomial 21, [35, 58, 70, 8, 77, 72, 42], ⟨27, true, (108003/500000)⟩⟩, ⟨.polynomial 68, [36, 31, 77, 72, 17, 32, 48], ⟨46, true, (6969/40000)⟩⟩, ⟨.polynomial 24, [10, 13, 60, 78, 26, 61, 43], ⟨47, true, (58541/500000)⟩⟩, ⟨.polynomial 61, [17, 29, 79, 67, 18, 28, 56], ⟨678, true, (109197/1000000)⟩⟩, ⟨.polynomial 62, [84, 33, 24, 78, 39, 67, 57], ⟨268, true, (114037/1000000)⟩⟩, ⟨.polynomial 25, [4, 82, 75], ⟨25, true, (201003/500000)⟩⟩]
def state27 : List Endpoint := [⟨25, true, (201003/500000)⟩, ⟨268, true, (114037/1000000)⟩, ⟨678, true, (109197/1000000)⟩, ⟨47, true, (58541/500000)⟩, ⟨46, true, (6969/40000)⟩, ⟨27, true, (108003/500000)⟩, ⟨256, true, (36659/200000)⟩, ⟨247, true, (210299/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 63, [11, 32, 70], ⟨37, true, (197159/500000)⟩⟩, ⟨.polynomial 26, [4, 84, 67], ⟨45, true, (151541/500000)⟩⟩, ⟨.polynomial 27, [6, 82, 38], ⟨48, true, (424389/1000000)⟩⟩, ⟨.polynomial 64, [35, 83, 5], ⟨78, true, (380323/1000000)⟩⟩, ⟨.polynomial 30, [38, 10, 13], ⟨235, true, (28877/62500)⟩⟩, ⟨.polynomial 65, [82, 6, 41], ⟨248, true, (364201/1000000)⟩⟩, ⟨.polynomial 32, [12, 7, 41], ⟨258, true, (253941/500000)⟩⟩, ⟨.polynomial 34, [78, 77, 15], ⟨137, true, (172069/500000)⟩⟩]
def state28 : List Endpoint := [⟨137, true, (172069/500000)⟩, ⟨258, true, (253941/500000)⟩, ⟨248, true, (364201/1000000)⟩, ⟨235, true, (28877/62500)⟩, ⟨78, true, (380323/1000000)⟩, ⟨48, true, (424389/1000000)⟩, ⟨45, true, (151541/500000)⟩, ⟨37, true, (197159/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 66, [74, 72, 24], ⟨145, true, (140399/500000)⟩⟩, ⟨.polynomial 36, [36], ⟨123, true, (43311/125000)⟩⟩, ⟨.polynomial 38, [1], ⟨134, false, (359601/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [71, 87, 94, 16, 95, 6], ⟨357, true, (158847/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [72, 88, 95, 17, 27, 2, 63], ⟨137, false, (113087/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [73, 89, 96, 18, 10, 7, 78], ⟨478, true, (879/5000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [74, 90, 97, 19, 96, 7], ⟨578, true, (41287/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [74, 24, 48, 26, 96, 39, 78], ⟨169, true, (232993/1000000)⟩⟩]
def state29 : List Endpoint := [⟨169, true, (232993/1000000)⟩, ⟨578, true, (41287/250000)⟩, ⟨478, true, (879/5000)⟩, ⟨137, false, (113087/200000)⟩, ⟨357, true, (158847/1000000)⟩, ⟨134, false, (359601/500000)⟩, ⟨123, true, (43311/125000)⟩, ⟨145, true, (140399/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [75, 4, 99, 15, 37, 74], ⟨78, false, (612231/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [76, 5, 100, 16, 30, 89], ⟨157, true, (18997/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [63, 88, 50, 29, 16, 93, 84], ⟨456, true, (16811/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [64, 89, 51, 30, 16, 92, 5], ⟨468, true, (7959/50000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [65, 90, 52, 31, 102, 40, 5], ⟨568, true, (211321/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [4, 23, 101, 53, 107, 50, 100], ⟨236, true, (134361/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [77, 2, 23, 99, 22, 20, 104], ⟨56, true, (76943/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [78, 3, 24, 100, 28, 26, 19], ⟨67, true, (180111/1000000)⟩⟩]
def state30 : List Endpoint := [⟨67, true, (180111/1000000)⟩, ⟨56, true, (76943/200000)⟩, ⟨236, true, (134361/1000000)⟩, ⟨568, true, (211321/1000000)⟩, ⟨468, true, (7959/50000)⟩, ⟨456, true, (16811/125000)⟩, ⟨157, true, (18997/200000)⟩, ⟨78, false, (612231/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨67, true, (180111/1000000)⟩, ⟨56, true, (76943/200000)⟩, ⟨236, true, (134361/1000000)⟩, ⟨568, true, (211321/1000000)⟩, ⟨468, true, (7959/50000)⟩, ⟨456, true, (16811/125000)⟩, ⟨157, true, (18997/200000)⟩, ⟨78, false, (612231/1000000)⟩, ⟨169, true, (232993/1000000)⟩, ⟨578, true, (41287/250000)⟩, ⟨137, false, (113087/200000)⟩, ⟨357, true, (158847/1000000)⟩, ⟨134, false, (359601/500000)⟩, ⟨123, true, (43311/125000)⟩, ⟨137, true, (172069/500000)⟩, ⟨235, true, (28877/62500)⟩, ⟨25, true, (201003/500000)⟩, ⟨268, true, (114037/1000000)⟩, ⟨256, true, (36659/200000)⟩, ⟨247, true, (210299/1000000)⟩, ⟨167, true, (79069/500000)⟩, ⟨356, true, (73089/500000)⟩, ⟨127, true, (30271/125000)⟩, ⟨149, true, (189679/1000000)⟩, ⟨15, true, (23061/200000)⟩, ⟨13, true, (8891/62500)⟩, ⟨358, true, (114199/1000000)⟩, ⟨38, true, (100333/1000000)⟩, ⟨234, true, (43311/125000)⟩, ⟨37, false, (309907/500000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (823020999341/1000000000000)⟩, ⟨145, false, (57829/125000)⟩, ⟨139, false, (42155301333/62500000000)⟩, ⟨359, false, (748573/1000000)⟩, ⟨135, false, (872319/1000000)⟩, ⟨129, false, (492948375129/1000000000000)⟩, ⟨258, false, (824486160723/1000000000000)⟩, ⟨125, false, (815365499247/1000000000000)⟩, ⟨248, false, (159560157749/250000000000)⟩, ⟨235, false, (748573/1000000)⟩, ⟨234, false, (638235585519/1000000000000)⟩, ⟨58, false, (875771/1000000)⟩, ⟨35, false, (872319/1000000)⟩, ⟨25, false, (676817293991/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67171/125000)⟩, ⟨345, true, (127681/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (67171/125000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 19, 24, 25, 30, 31, 32, 33, 34, 36, 37, 39, 44, 45, 51, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [39, 4, 17, 61, 60, 50, 9], ⟨567, true, (12939/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [39, 7, 23, 61, 29, 60, 59], ⟨347, true, (199899/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [36, 48, 53, 13, 27, 26, 67], ⟨17, true, (10189/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [13, 23, 57, 58, 61, 1], ⟨346, true, (60631/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [36, 10, 52, 54, 32, 19, 17], ⟨237, true, (73943/200000)⟩⟩, ⟨.polynomial 40, [47, 6, 69], ⟨568, false, (49757/125000)⟩⟩, ⟨.polynomial 41, [8, 67, 2], ⟨234, true, (348623/1000000)⟩⟩, ⟨.polynomial 42, [9, 25, 28], ⟨235, true, (231917/500000)⟩⟩]
def state31 : List Endpoint := [⟨235, true, (231917/500000)⟩, ⟨234, true, (348623/1000000)⟩, ⟨568, false, (49757/125000)⟩, ⟨237, true, (73943/200000)⟩, ⟨346, true, (60631/500000)⟩, ⟨17, true, (10189/100000)⟩, ⟨347, true, (199899/1000000)⟩, ⟨567, true, (12939/125000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 44, [26, 25, 11], ⟨258, true, (508653/1000000)⟩⟩, ⟨.polynomial 47, [64, 61, 17], ⟨139, true, (418993/1000000)⟩⟩, ⟨.polynomial 67, [60, 58, 16], ⟨145, true, (56197/200000)⟩⟩, ⟨.polynomial 3, [81, 77, 27, 38, 54], ⟨28, true, (120227/1000000)⟩⟩, ⟨.polynomial 5, [82, 38, 80, 75, 52], ⟨38, true, (100407/1000000)⟩⟩, ⟨.polynomial 48, [26, 39, 76, 69, 53], ⟨138, true, (69539/500000)⟩⟩, ⟨.polynomial 49, [73, 0, 71, 70, 26], ⟨358, true, (114431/1000000)⟩⟩, ⟨.polynomial 51, [8, 4, 77, 74, 27], ⟨245, true, (231603/1000000)⟩⟩]
def state32 : List Endpoint := [⟨245, true, (231603/1000000)⟩, ⟨358, true, (114431/1000000)⟩, ⟨138, true, (69539/500000)⟩, ⟨38, true, (100407/1000000)⟩, ⟨28, true, (120227/1000000)⟩, ⟨145, true, (56197/200000)⟩, ⟨139, true, (418993/1000000)⟩, ⟨258, true, (508653/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 8, [84, 76, 83, 8, 60], ⟨357, true, (31819/200000)⟩⟩, ⟨.polynomial 9, [84, 8, 83, 77, 61], ⟨578, true, (165253/1000000)⟩⟩, ⟨.polynomial 53, [42, 1, 85, 74, 61], ⟨157, true, (47509/500000)⟩⟩, ⟨.polynomial 54, [88, 9, 84, 32, 55], ⟨13, true, (4513/31250)⟩⟩, ⟨.polynomial 10, [89, 43, 85, 82, 56], ⟨14, true, (27433/200000)⟩⟩, ⟨.polynomial 11, [1, 68, 86, 77, 54], ⟨15, true, (115603/1000000)⟩⟩, ⟨.polynomial 13, [80, 69, 12, 11, 57], ⟨149, true, (192253/1000000)⟩⟩, ⟨.polynomial 55, [24, 76, 87, 44, 17], ⟨36, true, (24807/200000)⟩⟩]
def state33 : List Endpoint := [⟨36, true, (24807/200000)⟩, ⟨149, true, (192253/1000000)⟩, ⟨15, true, (115603/1000000)⟩, ⟨14, true, (27433/200000)⟩, ⟨13, true, (4513/31250)⟩, ⟨157, true, (47509/500000)⟩, ⟨578, true, (165253/1000000)⟩, ⟨357, true, (31819/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 56, [37, 91, 38, 40, 19, 2, 67], ⟨127, true, (244531/1000000)⟩⟩, ⟨.polynomial 57, [24, 12, 79, 91, 8, 89, 32], ⟨356, true, (36641/250000)⟩⟩, ⟨.polynomial 16, [81, 45, 80, 88, 40, 87, 67], ⟨167, true, (159091/1000000)⟩⟩, ⟨.polynomial 58, [86, 2, 16, 22, 85, 87, 62], ⟨247, true, (212171/1000000)⟩⟩, ⟨.polynomial 59, [12, 83, 33, 41, 89, 84, 40], ⟨256, true, (184481/1000000)⟩⟩, ⟨.polynomial 21, [45, 77, 89, 8, 96, 91, 61], ⟨27, true, (216409/1000000)⟩⟩, ⟨.polynomial 68, [46, 34, 96, 91, 18, 35, 67], ⟨46, true, (87753/500000)⟩⟩, ⟨.polynomial 24, [10, 13, 79, 97, 28, 80, 62], ⟨47, true, (4699/40000)⟩⟩]
def state34 : List Endpoint := [⟨47, true, (4699/40000)⟩, ⟨46, true, (87753/500000)⟩, ⟨27, true, (216409/1000000)⟩, ⟨256, true, (184481/1000000)⟩, ⟨247, true, (212171/1000000)⟩, ⟨167, true, (159091/1000000)⟩, ⟨356, true, (36641/250000)⟩, ⟨127, true, (244531/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨47, true, (4699/40000)⟩, ⟨46, true, (87753/500000)⟩, ⟨27, true, (216409/1000000)⟩, ⟨256, true, (184481/1000000)⟩, ⟨247, true, (212171/1000000)⟩, ⟨167, true, (159091/1000000)⟩, ⟨356, true, (36641/250000)⟩, ⟨127, true, (244531/1000000)⟩, ⟨36, true, (24807/200000)⟩, ⟨149, true, (192253/1000000)⟩, ⟨15, true, (115603/1000000)⟩, ⟨13, true, (4513/31250)⟩, ⟨157, true, (47509/500000)⟩, ⟨358, true, (114431/1000000)⟩, ⟨38, true, (100407/1000000)⟩, ⟨139, true, (418993/1000000)⟩, ⟨235, true, (231917/500000)⟩, ⟨234, true, (348623/1000000)⟩, ⟨237, true, (73943/200000)⟩, ⟨567, true, (12939/125000)⟩, ⟨67, true, (180111/1000000)⟩, ⟨56, true, (76943/200000)⟩, ⟨236, true, (134361/1000000)⟩, ⟨568, true, (211321/1000000)⟩, ⟨468, true, (7959/50000)⟩, ⟨25, true, (201003/500000)⟩, ⟨37, false, (309907/500000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (823020999341/1000000000000)⟩, ⟨145, false, (57829/125000)⟩, ⟨139, false, (42155301333/62500000000)⟩, ⟨135, false, (872319/1000000)⟩, ⟨129, false, (492948375129/1000000000000)⟩, ⟨258, false, (824486160723/1000000000000)⟩, ⟨125, false, (815365499247/1000000000000)⟩, ⟨248, false, (159560157749/250000000000)⟩, ⟨235, false, (748573/1000000)⟩, ⟨234, false, (638235585519/1000000000000)⟩, ⟨58, false, (875771/1000000)⟩, ⟨35, false, (872319/1000000)⟩, ⟨25, false, (676817293991/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67171/125000)⟩, ⟨345, true, (127681/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (67171/125000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 17, 19, 22, 24, 25, 27, 31, 32, 33, 34, 35, 36, 48, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 61, [13, 20, 62, 50, 14, 19, 39], ⟨678, true, (10953/100000)⟩⟩, ⟨.polynomial 62, [67, 24, 17, 61, 26, 50, 40], ⟨268, true, (57419/500000)⟩⟩, ⟨.polynomial 25, [4, 65, 58], ⟨25, true, (402409/1000000)⟩⟩, ⟨.polynomial 63, [11, 23, 53], ⟨37, true, (198573/500000)⟩⟩, ⟨.polynomial 26, [4, 67, 50], ⟨45, true, (12139/40000)⟩⟩, ⟨.polynomial 27, [6, 65, 29], ⟨48, true, (213843/500000)⟩⟩, ⟨.polynomial 64, [26, 66, 5], ⟨78, true, (382641/1000000)⟩⟩, ⟨.polynomial 30, [29, 10, 13], ⟨235, true, (232703/500000)⟩⟩]
def state35 : List Endpoint := [⟨235, true, (232703/500000)⟩, ⟨78, true, (382641/1000000)⟩, ⟨48, true, (213843/500000)⟩, ⟨45, true, (12139/40000)⟩, ⟨37, true, (198573/500000)⟩, ⟨25, true, (402409/1000000)⟩, ⟨268, true, (57419/500000)⟩, ⟨678, true, (10953/100000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 65, [65, 6, 32], ⟨248, true, (183509/500000)⟩⟩, ⟨.polynomial 32, [12, 7, 32], ⟨258, true, (6383/12500)⟩⟩, ⟨.polynomial 34, [61, 60, 15], ⟨137, true, (345091/1000000)⟩⟩, ⟨.polynomial 66, [57, 55, 23], ⟨145, true, (140509/500000)⟩⟩, ⟨.polynomial 36, [29], ⟨123, true, (348623/1000000)⟩⟩, ⟨.polynomial 38, [1], ⟨134, false, (359491/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [54, 70, 77, 16, 78, 6], ⟨357, true, (159311/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [55, 71, 78, 17, 26, 2, 46], ⟨137, false, (112969/200000)⟩⟩]
def state36 : List Endpoint := [⟨137, false, (112969/200000)⟩, ⟨357, true, (159311/1000000)⟩, ⟨134, false, (359491/500000)⟩, ⟨123, true, (348623/1000000)⟩, ⟨145, true, (140509/500000)⟩, ⟨137, true, (345091/1000000)⟩, ⟨258, true, (6383/12500)⟩, ⟨248, true, (183509/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [56, 72, 79, 18, 10, 7, 61], ⟨478, true, (552/3125)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [57, 73, 80, 19, 79, 7], ⟨578, true, (82763/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [57, 24, 39, 26, 79, 33, 61], ⟨169, true, (236771/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [58, 4, 82, 15, 33, 57], ⟨78, false, (611757/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [59, 5, 83, 16, 30, 72], ⟨157, true, (95101/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [47, 71, 41, 29, 16, 76, 67], ⟨456, true, (67329/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [48, 72, 42, 30, 16, 75, 5], ⟨468, true, (31991/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [49, 73, 43, 31, 85, 36, 5], ⟨568, true, (211617/1000000)⟩⟩]
def state37 : List Endpoint := [⟨568, true, (211617/1000000)⟩, ⟨468, true, (31991/200000)⟩, ⟨456, true, (67329/500000)⟩, ⟨157, true, (95101/1000000)⟩, ⟨78, false, (611757/1000000)⟩, ⟨169, true, (236771/1000000)⟩, ⟨578, true, (82763/500000)⟩, ⟨478, true, (552/3125)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [4, 23, 84, 44, 90, 42, 83], ⟨236, true, (67533/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [60, 2, 23, 82, 22, 20, 87], ⟨56, true, (192587/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [61, 3, 24, 83, 28, 26, 19], ⟨67, true, (180907/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [62, 4, 25, 84, 83, 73, 9], ⟨567, true, (103567/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [62, 7, 35, 84, 45, 83, 82], ⟨347, true, (200179/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [13, 34, 79, 80, 83, 0], ⟨346, true, (60717/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [59, 9, 74, 76, 47, 22, 17], ⟨237, true, (372099/1000000)⟩⟩, ⟨.polynomial 40, [69, 5, 91], ⟨568, false, (397597/1000000)⟩⟩]
def state38 : List Endpoint := [⟨568, false, (397597/1000000)⟩, ⟨237, true, (372099/1000000)⟩, ⟨346, true, (60717/500000)⟩, ⟨347, true, (200179/1000000)⟩, ⟨567, true, (103567/1000000)⟩, ⟨67, true, (180907/1000000)⟩, ⟨56, true, (192587/500000)⟩, ⟨236, true, (67533/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨568, false, (397597/1000000)⟩, ⟨237, true, (372099/1000000)⟩, ⟨346, true, (60717/500000)⟩, ⟨567, true, (103567/1000000)⟩, ⟨67, true, (180907/1000000)⟩, ⟨56, true, (192587/500000)⟩, ⟨236, true, (67533/500000)⟩, ⟨568, true, (211617/1000000)⟩, ⟨468, true, (31991/200000)⟩, ⟨456, true, (67329/500000)⟩, ⟨157, true, (95101/1000000)⟩, ⟨78, false, (611757/1000000)⟩, ⟨169, true, (236771/1000000)⟩, ⟨478, true, (552/3125)⟩, ⟨134, false, (359491/500000)⟩, ⟨123, true, (348623/1000000)⟩, ⟨137, true, (345091/1000000)⟩, ⟨25, true, (402409/1000000)⟩, ⟨256, true, (184481/1000000)⟩, ⟨247, true, (212171/1000000)⟩, ⟨356, true, (36641/250000)⟩, ⟨149, true, (192253/1000000)⟩, ⟨15, true, (115603/1000000)⟩, ⟨13, true, (4513/31250)⟩, ⟨358, true, (114431/1000000)⟩, ⟨38, true, (100407/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (823020999341/1000000000000)⟩, ⟨145, false, (57829/125000)⟩, ⟨139, false, (42155301333/62500000000)⟩, ⟨135, false, (872319/1000000)⟩, ⟨129, false, (492948375129/1000000000000)⟩, ⟨258, false, (824486160723/1000000000000)⟩, ⟨125, false, (815365499247/1000000000000)⟩, ⟨248, false, (159560157749/250000000000)⟩, ⟨235, false, (748573/1000000)⟩, ⟨234, false, (638235585519/1000000000000)⟩, ⟨58, false, (875771/1000000)⟩, ⟨35, false, (872319/1000000)⟩, ⟨25, false, (676817293991/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67171/125000)⟩, ⟨345, true, (127681/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (67171/125000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18, 19, 21, 29, 35, 36, 38, 41, 42, 43, 45, 46, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 41, [6, 56, 2], ⟨234, true, (699/2000)⟩⟩, ⟨.polynomial 42, [7, 19, 21], ⟨235, true, (466111/1000000)⟩⟩, ⟨.polynomial 47, [52, 49, 14], ⟨139, true, (422771/1000000)⟩⟩, ⟨.polynomial 67, [48, 46, 13], ⟨145, true, (281101/1000000)⟩⟩, ⟨.polynomial 3, [69, 65, 21, 29, 42], ⟨28, true, (120307/1000000)⟩⟩, ⟨.polynomial 69, [28, 66, 30, 27, 43], ⟨18, true, (641/5000)⟩⟩, ⟨.polynomial 5, [71, 30, 69, 64, 41], ⟨38, true, (25109/250000)⟩⟩, ⟨.polynomial 48, [22, 31, 65, 58, 42], ⟨138, true, (17439/125000)⟩⟩]
def state39 : List Endpoint := [⟨138, true, (17439/125000)⟩, ⟨38, true, (25109/250000)⟩, ⟨18, true, (641/5000)⟩, ⟨28, true, (120307/1000000)⟩, ⟨145, true, (281101/1000000)⟩, ⟨139, true, (422771/1000000)⟩, ⟨235, true, (466111/1000000)⟩, ⟨234, true, (699/2000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 49, [62, 0, 60, 59, 22], ⟨358, true, (114543/1000000)⟩⟩, ⟨.polynomial 51, [8, 5, 66, 63, 23], ⟨245, true, (232073/1000000)⟩⟩, ⟨.polynomial 8, [73, 65, 72, 8, 49], ⟨357, true, (9963/62500)⟩⟩, ⟨.polynomial 53, [33, 0, 73, 62, 49], ⟨157, true, (47557/500000)⟩⟩, ⟨.polynomial 54, [76, 9, 72, 27, 43], ⟨13, true, (145531/1000000)⟩⟩, ⟨.polynomial 10, [77, 34, 73, 70, 44], ⟨14, true, (2753/20000)⟩⟩, ⟨.polynomial 11, [1, 56, 74, 65, 43], ⟨15, true, (115757/1000000)⟩⟩, ⟨.polynomial 13, [68, 57, 12, 11, 45], ⟨149, true, (96763/500000)⟩⟩]
def state40 : List Endpoint := [⟨149, true, (96763/500000)⟩, ⟨15, true, (115757/1000000)⟩, ⟨14, true, (2753/20000)⟩, ⟨13, true, (145531/1000000)⟩, ⟨157, true, (47557/500000)⟩, ⟨357, true, (9963/62500)⟩, ⟨245, true, (232073/1000000)⟩, ⟨358, true, (114543/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 55, [21, 64, 75, 36, 16], ⟨36, true, (15547/125000)⟩⟩, ⟨.polynomial 56, [32, 79, 33, 34, 18, 2, 55], ⟨127, true, (122869/500000)⟩⟩, ⟨.polynomial 57, [21, 11, 67, 79, 7, 77, 29], ⟨356, true, (146739/1000000)⟩⟩, ⟨.polynomial 16, [69, 38, 68, 76, 35, 75, 55], ⟨167, true, (159503/1000000)⟩⟩, ⟨.polynomial 58, [74, 2, 16, 21, 73, 75, 50], ⟨247, true, (42633/200000)⟩⟩, ⟨.polynomial 59, [11, 71, 30, 36, 77, 72, 35], ⟨256, true, (4627/25000)⟩⟩, ⟨.polynomial 21, [39, 65, 77, 8, 84, 79, 50], ⟨27, true, (54147/250000)⟩⟩, ⟨.polynomial 68, [40, 31, 84, 79, 18, 32, 55], ⟨46, true, (22/125)⟩⟩]
def state41 : List Endpoint := [⟨46, true, (22/125)⟩, ⟨27, true, (54147/250000)⟩, ⟨256, true, (4627/25000)⟩, ⟨247, true, (42633/200000)⟩, ⟨167, true, (159503/1000000)⟩, ⟨356, true, (146739/1000000)⟩, ⟨127, true, (122869/500000)⟩, ⟨36, true, (15547/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 70, [9, 37, 18, 69, 85, 67, 51], ⟨47, true, (117751/1000000)⟩⟩, ⟨.polynomial 61, [16, 29, 86, 74, 18, 28, 63], ⟨678, true, (27417/250000)⟩⟩, ⟨.polynomial 62, [91, 33, 24, 85, 43, 74, 64], ⟨268, true, (23031/200000)⟩⟩, ⟨.polynomial 25, [4, 89, 82], ⟨25, true, (100647/250000)⟩⟩, ⟨.polynomial 63, [11, 32, 77], ⟨37, true, (398283/1000000)⟩⟩, ⟨.polynomial 26, [4, 91, 74], ⟨45, true, (303751/1000000)⟩⟩, ⟨.polynomial 27, [6, 89, 38], ⟨48, true, (85791/200000)⟩⟩, ⟨.polynomial 64, [35, 90, 5], ⟨78, true, (15343/40000)⟩⟩]
def state42 : List Endpoint := [⟨78, true, (15343/40000)⟩, ⟨48, true, (85791/200000)⟩, ⟨45, true, (303751/1000000)⟩, ⟨37, true, (398283/1000000)⟩, ⟨25, true, (100647/250000)⟩, ⟨268, true, (23031/200000)⟩, ⟨678, true, (27417/250000)⟩, ⟨47, true, (117751/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 30, [38, 10, 13], ⟨235, true, (93377/200000)⟩⟩, ⟨.polynomial 65, [89, 6, 41], ⟨248, true, (36811/100000)⟩⟩, ⟨.polynomial 32, [12, 7, 41], ⟨258, true, (127963/250000)⟩⟩, ⟨.polynomial 34, [85, 84, 15], ⟨137, true, (345503/1000000)⟩⟩, ⟨.polynomial 66, [81, 79, 24], ⟨145, true, (140557/500000)⟩⟩, ⟨.polynomial 36, [36], ⟨123, true, (699/2000)⟩⟩, ⟨.polynomial 38, [1], ⟨134, false, (359443/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [78, 94, 101, 16, 102, 6], ⟨357, true, (79757/500000)⟩⟩]
def state43 : List Endpoint := [⟨357, true, (79757/500000)⟩, ⟨134, false, (359443/500000)⟩, ⟨123, true, (699/2000)⟩, ⟨145, true, (140557/500000)⟩, ⟨137, true, (345503/1000000)⟩, ⟨258, true, (127963/250000)⟩, ⟨248, true, (36811/100000)⟩, ⟨235, true, (93377/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨357, true, (79757/500000)⟩, ⟨134, false, (359443/500000)⟩, ⟨123, true, (699/2000)⟩, ⟨137, true, (345503/1000000)⟩, ⟨258, true, (127963/250000)⟩, ⟨248, true, (36811/100000)⟩, ⟨235, true, (93377/200000)⟩, ⟨78, true, (15343/40000)⟩, ⟨48, true, (85791/200000)⟩, ⟨45, true, (303751/1000000)⟩, ⟨37, true, (398283/1000000)⟩, ⟨25, true, (100647/250000)⟩, ⟨268, true, (23031/200000)⟩, ⟨678, true, (27417/250000)⟩, ⟨47, true, (117751/1000000)⟩, ⟨27, true, (54147/250000)⟩, ⟨256, true, (4627/25000)⟩, ⟨247, true, (42633/200000)⟩, ⟨167, true, (159503/1000000)⟩, ⟨356, true, (146739/1000000)⟩, ⟨127, true, (122869/500000)⟩, ⟨36, true, (15547/125000)⟩, ⟨149, true, (96763/500000)⟩, ⟨15, true, (115757/1000000)⟩, ⟨13, true, (145531/1000000)⟩, ⟨358, true, (114543/1000000)⟩, ⟨38, true, (25109/250000)⟩, ⟨139, true, (422771/1000000)⟩, ⟨234, true, (699/2000)⟩, ⟨237, true, (372099/1000000)⟩, ⟨67, true, (180907/1000000)⟩, ⟨56, true, (192587/500000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (823020999341/1000000000000)⟩, ⟨145, false, (57829/125000)⟩, ⟨139, false, (42155301333/62500000000)⟩, ⟨135, false, (872319/1000000)⟩, ⟨129, false, (492948375129/1000000000000)⟩, ⟨258, false, (824486160723/1000000000000)⟩, ⟨125, false, (815365499247/1000000000000)⟩, ⟨248, false, (159560157749/250000000000)⟩, ⟨235, false, (748573/1000000)⟩, ⟨234, false, (638235585519/1000000000000)⟩, ⟨58, false, (875771/1000000)⟩, ⟨35, false, (872319/1000000)⟩, ⟨25, false, (676817293991/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67171/125000)⟩, ⟨345, true, (127681/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (67171/125000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 31, 33, 37, 39, 41, 44, 45, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [45, 61, 68, 15, 24, 2, 36], ⟨137, false, (564571/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [46, 62, 69, 16, 9, 6, 51], ⟨478, true, (35393/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [47, 63, 70, 17, 69, 6], ⟨578, true, (165693/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [47, 22, 34, 24, 69, 30, 51], ⟨169, true, (23861/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [48, 4, 72, 14, 48], ⟨37, false, (123961/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [49, 5, 73, 15, 31, 48], ⟨78, false, (611551/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [50, 6, 74, 16, 29, 63], ⟨157, true, (23789/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [2, 62, 37, 28, 16, 67, 58], ⟨456, true, (26949/200000)⟩⟩]
def state44 : List Endpoint := [⟨456, true, (26949/200000)⟩, ⟨157, true, (23789/250000)⟩, ⟨78, false, (611551/1000000)⟩, ⟨37, false, (123961/200000)⟩, ⟨169, true, (23861/100000)⟩, ⟨578, true, (165693/1000000)⟩, ⟨478, true, (35393/200000)⟩, ⟨137, false, (564571/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [3, 63, 38, 29, 16, 66, 6], ⟨468, true, (80129/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [4, 64, 39, 30, 76, 34, 6], ⟨568, true, (211753/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [4, 23, 75, 40, 81, 39, 74], ⟨236, true, (135443/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [51, 2, 23, 73, 22, 20, 78], ⟨56, true, (48179/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [52, 3, 24, 74, 27, 26, 19], ⟨67, true, (90651/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [53, 4, 25, 75, 74, 64, 10], ⟨567, true, (12949/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [53, 7, 34, 75, 42, 74, 73], ⟨347, true, (25037/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [14, 33, 70, 71, 74, 0], ⟨346, true, (121513/1000000)⟩⟩]
def state45 : List Endpoint := [⟨346, true, (121513/1000000)⟩, ⟨347, true, (25037/125000)⟩, ⟨567, true, (12949/125000)⟩, ⟨67, true, (90651/500000)⟩, ⟨56, true, (48179/125000)⟩, ⟨236, true, (135443/1000000)⟩, ⟨568, true, (211753/1000000)⟩, ⟨468, true, (80129/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [50, 9, 65, 67, 44, 22, 18], ⟨237, true, (373097/1000000)⟩⟩, ⟨.polynomial 40, [60, 5, 82], ⟨568, false, (397339/1000000)⟩⟩, ⟨.polynomial 41, [7, 80, 2], ⟨234, true, (87489/250000)⟩⟩, ⟨.polynomial 42, [8, 35, 38], ⟨235, true, (233631/500000)⟩⟩, ⟨.polynomial 47, [76, 73, 16], ⟨139, true, (42461/100000)⟩⟩, ⟨.polynomial 67, [72, 70, 14], ⟨145, true, (70289/250000)⟩⟩, ⟨.polynomial 3, [93, 89, 33, 48, 66], ⟨28, true, (120341/1000000)⟩⟩, ⟨.polynomial 69, [47, 90, 49, 46, 67], ⟨18, true, (129109/1000000)⟩⟩]
def state46 : List Endpoint := [⟨18, true, (129109/1000000)⟩, ⟨28, true, (120341/1000000)⟩, ⟨145, true, (70289/250000)⟩, ⟨139, true, (42461/100000)⟩, ⟨235, true, (233631/500000)⟩, ⟨234, true, (87489/250000)⟩, ⟨568, false, (397339/1000000)⟩, ⟨237, true, (373097/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 5, [95, 49, 93, 88, 65], ⟨38, true, (2009/20000)⟩⟩, ⟨.polynomial 48, [27, 50, 89, 82, 66], ⟨138, true, (69849/500000)⟩⟩, ⟨.polynomial 49, [86, 0, 84, 83, 27], ⟨358, true, (3581/31250)⟩⟩, ⟨.polynomial 51, [8, 5, 90, 87, 28], ⟨245, true, (232309/1000000)⟩⟩, ⟨.polynomial 8, [97, 89, 96, 8, 73], ⟨357, true, (79783/500000)⟩⟩, ⟨.polynomial 53, [52, 0, 97, 86, 73], ⟨157, true, (95163/1000000)⟩⟩, ⟨.polynomial 54, [100, 9, 96, 32, 67], ⟨13, true, (36511/250000)⟩⟩, ⟨.polynomial 10, [101, 53, 97, 94, 68], ⟨14, true, (13789/100000)⟩⟩]
def state47 : List Endpoint := [⟨14, true, (13789/100000)⟩, ⟨13, true, (36511/250000)⟩, ⟨157, true, (95163/1000000)⟩, ⟨357, true, (79783/500000)⟩, ⟨245, true, (232309/1000000)⟩, ⟨358, true, (3581/31250)⟩, ⟨138, true, (69849/500000)⟩, ⟨38, true, (2009/20000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨14, true, (13789/100000)⟩, ⟨13, true, (36511/250000)⟩, ⟨157, true, (95163/1000000)⟩, ⟨357, true, (79783/500000)⟩, ⟨245, true, (232309/1000000)⟩, ⟨358, true, (3581/31250)⟩, ⟨38, true, (2009/20000)⟩, ⟨18, true, (129109/1000000)⟩, ⟨28, true, (120341/1000000)⟩, ⟨145, true, (70289/250000)⟩, ⟨139, true, (42461/100000)⟩, ⟨235, true, (233631/500000)⟩, ⟨234, true, (87489/250000)⟩, ⟨568, false, (397339/1000000)⟩, ⟨237, true, (373097/1000000)⟩, ⟨567, true, (12949/125000)⟩, ⟨67, true, (90651/500000)⟩, ⟨56, true, (48179/125000)⟩, ⟨236, true, (135443/1000000)⟩, ⟨568, true, (211753/1000000)⟩, ⟨468, true, (80129/500000)⟩, ⟨456, true, (26949/200000)⟩, ⟨78, false, (611551/1000000)⟩, ⟨478, true, (35393/200000)⟩, ⟨134, false, (359443/500000)⟩, ⟨123, true, (699/2000)⟩, ⟨137, true, (345503/1000000)⟩, ⟨25, true, (100647/250000)⟩, ⟨247, true, (42633/200000)⟩, ⟨356, true, (146739/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (823020999341/1000000000000)⟩, ⟨145, false, (57829/125000)⟩, ⟨139, false, (42155301333/62500000000)⟩, ⟨135, false, (872319/1000000)⟩, ⟨129, false, (492948375129/1000000000000)⟩, ⟨258, false, (824486160723/1000000000000)⟩, ⟨125, false, (815365499247/1000000000000)⟩, ⟨248, false, (159560157749/250000000000)⟩, ⟨235, false, (748573/1000000)⟩, ⟨234, false, (638235585519/1000000000000)⟩, ⟨58, false, (875771/1000000)⟩, ⟨35, false, (872319/1000000)⟩, ⟨25, false, (676817293991/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67171/125000)⟩, ⟨345, true, (127681/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (67171/125000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 26, 30, 33, 34, 35, 43, 49, 51, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 11, [1, 46, 64, 55, 33], ⟨15, true, (115827/1000000)⟩⟩, ⟨.polynomial 13, [58, 47, 11, 10, 35], ⟨149, true, (38829/200000)⟩⟩, ⟨.polynomial 55, [19, 54, 65, 31, 15], ⟨36, true, (62279/500000)⟩⟩, ⟨.polynomial 56, [28, 69, 29, 30, 17, 2, 45], ⟨127, true, (49251/200000)⟩⟩, ⟨.polynomial 57, [19, 10, 57, 69, 7, 67, 26], ⟨356, true, (146819/1000000)⟩⟩, ⟨.polynomial 16, [59, 33, 58, 66, 31, 65, 45], ⟨167, true, (39927/250000)⟩⟩, ⟨.polynomial 58, [64, 2, 15, 20, 63, 65, 40], ⟨247, true, (106793/500000)⟩⟩, ⟨.polynomial 59, [11, 61, 28, 32, 67, 62, 31], ⟨256, true, (92671/500000)⟩⟩]
def state48 : List Endpoint := [⟨256, true, (92671/500000)⟩, ⟨247, true, (106793/500000)⟩, ⟨167, true, (39927/250000)⟩, ⟨356, true, (146819/1000000)⟩, ⟨127, true, (49251/200000)⟩, ⟨36, true, (62279/500000)⟩, ⟨149, true, (38829/200000)⟩, ⟨15, true, (115827/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 21, [35, 55, 67, 8, 74, 69, 40], ⟨27, true, (6771/31250)⟩⟩, ⟨.polynomial 68, [36, 29, 74, 69, 17, 30, 45], ⟨46, true, (176201/1000000)⟩⟩, ⟨.polynomial 70, [9, 33, 17, 59, 75, 57, 41], ⟨47, true, (58957/500000)⟩⟩, ⟨.polynomial 61, [16, 27, 76, 64, 17, 26, 53], ⟨678, true, (54867/500000)⟩⟩, ⟨.polynomial 62, [81, 31, 23, 75, 39, 64, 54], ⟨268, true, (7207/62500)⟩⟩, ⟨.polynomial 25, [4, 79, 72], ⟨25, true, (25167/62500)⟩⟩, ⟨.polynomial 63, [11, 30, 67], ⟨37, true, (19943/50000)⟩⟩, ⟨.polynomial 26, [4, 81, 64], ⟨45, true, (151957/500000)⟩⟩]
def state49 : List Endpoint := [⟨45, true, (151957/500000)⟩, ⟨37, true, (19943/50000)⟩, ⟨25, true, (25167/62500)⟩, ⟨268, true, (7207/62500)⟩, ⟨678, true, (54867/500000)⟩, ⟨47, true, (58957/500000)⟩, ⟨46, true, (176201/1000000)⟩, ⟨27, true, (6771/31250)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 27, [6, 79, 36], ⟨48, true, (429459/1000000)⟩⟩, ⟨.polynomial 64, [33, 80, 5], ⟨78, true, (96009/250000)⟩⟩, ⟨.polynomial 30, [36, 10, 13], ⟨235, true, (116901/250000)⟩⟩, ⟨.polynomial 65, [79, 6, 39], ⟨248, true, (36857/100000)⟩⟩, ⟨.polynomial 32, [12, 7, 39], ⟨258, true, (512407/1000000)⟩⟩, ⟨.polynomial 34, [75, 74, 15], ⟨137, true, (86427/250000)⟩⟩, ⟨.polynomial 66, [71, 69, 24], ⟨145, true, (281163/1000000)⟩⟩, ⟨.polynomial 36, [35], ⟨123, true, (87489/250000)⟩⟩]
def state50 : List Endpoint := [⟨123, true, (87489/250000)⟩, ⟨145, true, (281163/1000000)⟩, ⟨137, true, (86427/250000)⟩, ⟨258, true, (512407/1000000)⟩, ⟨248, true, (36857/100000)⟩, ⟨235, true, (116901/250000)⟩, ⟨78, true, (96009/250000)⟩, ⟨48, true, (429459/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 38, [1], ⟨134, false, (718837/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [68, 84, 91, 16, 92, 6], ⟨357, true, (159613/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [69, 85, 92, 17, 27, 2, 60], ⟨137, false, (282219/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [70, 86, 93, 18, 10, 7, 75], ⟨478, true, (177097/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [71, 87, 94, 19, 93, 7], ⟨578, true, (165769/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [71, 24, 46, 26, 93, 39, 75], ⟨169, true, (239521/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [72, 4, 96, 15, 72], ⟨37, false, (309853/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [73, 5, 97, 16, 37, 72], ⟨78, false, (12229/20000)⟩⟩]
def state51 : List Endpoint := [⟨78, false, (12229/20000)⟩, ⟨37, false, (309853/500000)⟩, ⟨169, true, (239521/1000000)⟩, ⟨578, true, (165769/1000000)⟩, ⟨478, true, (177097/1000000)⟩, ⟨137, false, (282219/500000)⟩, ⟨357, true, (159613/1000000)⟩, ⟨134, false, (718837/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [74, 6, 98, 17, 31, 87], ⟨157, true, (47591/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [2, 86, 49, 30, 17, 91, 82], ⟨456, true, (67399/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [3, 87, 50, 31, 17, 90, 6], ⟨468, true, (32079/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [4, 88, 51, 32, 100, 40, 6], ⟨568, true, (21183/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [4, 24, 99, 52, 105, 50, 98], ⟨236, true, (67801/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [75, 2, 24, 97, 23, 21, 102], ⟨56, true, (385573/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [76, 3, 25, 98, 29, 27, 20], ⟨67, true, (18151/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [77, 4, 26, 99, 98, 88, 10], ⟨567, true, (103603/1000000)⟩⟩]
def state52 : List Endpoint := [⟨567, true, (103603/1000000)⟩, ⟨67, true, (18151/100000)⟩, ⟨56, true, (385573/1000000)⟩, ⟨236, true, (67801/500000)⟩, ⟨568, true, (21183/100000)⟩, ⟨468, true, (32079/200000)⟩, ⟨456, true, (67399/500000)⟩, ⟨157, true, (47591/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨567, true, (103603/1000000)⟩, ⟨67, true, (18151/100000)⟩, ⟨56, true, (385573/1000000)⟩, ⟨236, true, (67801/500000)⟩, ⟨568, true, (21183/100000)⟩, ⟨468, true, (32079/200000)⟩, ⟨456, true, (67399/500000)⟩, ⟨157, true, (47591/500000)⟩, ⟨78, false, (12229/20000)⟩, ⟨169, true, (239521/1000000)⟩, ⟨478, true, (177097/1000000)⟩, ⟨137, false, (282219/500000)⟩, ⟨134, false, (718837/1000000)⟩, ⟨123, true, (87489/250000)⟩, ⟨137, true, (86427/250000)⟩, ⟨235, true, (116901/250000)⟩, ⟨25, true, (25167/62500)⟩, ⟨256, true, (92671/500000)⟩, ⟨247, true, (106793/500000)⟩, ⟨167, true, (39927/250000)⟩, ⟨356, true, (146819/1000000)⟩, ⟨127, true, (49251/200000)⟩, ⟨149, true, (38829/200000)⟩, ⟨15, true, (115827/1000000)⟩, ⟨13, true, (36511/250000)⟩, ⟨358, true, (3581/31250)⟩, ⟨38, true, (2009/20000)⟩, ⟨234, true, (87489/250000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (823020999341/1000000000000)⟩, ⟨145, false, (57829/125000)⟩, ⟨139, false, (42155301333/62500000000)⟩, ⟨135, false, (872319/1000000)⟩, ⟨129, false, (492948375129/1000000000000)⟩, ⟨258, false, (824486160723/1000000000000)⟩, ⟨125, false, (815365499247/1000000000000)⟩, ⟨248, false, (159560157749/250000000000)⟩, ⟨235, false, (748573/1000000)⟩, ⟨234, false, (638235585519/1000000000000)⟩, ⟨58, false, (875771/1000000)⟩, ⟨35, false, (872319/1000000)⟩, ⟨25, false, (676817293991/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67171/125000)⟩, ⟨345, true, (127681/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (67171/125000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 15, 16, 18, 21, 26, 32, 33, 34, 35, 36, 38, 39, 41, 45, 46, 52, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [35, 7, 21, 57, 27, 56, 55], ⟨347, true, (50089/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [12, 20, 52, 53, 56, 0], ⟨346, true, (121551/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [32, 9, 47, 49, 29, 17, 15], ⟨237, true, (186803/500000)⟩⟩, ⟨.polynomial 40, [42, 5, 64], ⟨568, false, (198599/500000)⟩⟩, ⟨.polynomial 41, [7, 62, 2], ⟨234, true, (350153/1000000)⟩⟩, ⟨.polynomial 42, [8, 22, 25], ⟨235, true, (467763/1000000)⟩⟩, ⟨.polynomial 47, [58, 55, 15], ⟨139, true, (425521/1000000)⟩⟩, ⟨.polynomial 67, [54, 52, 14], ⟨145, true, (140591/500000)⟩⟩]
def state53 : List Endpoint := [⟨145, true, (140591/500000)⟩, ⟨139, true, (425521/1000000)⟩, ⟨235, true, (467763/1000000)⟩, ⟨234, true, (350153/1000000)⟩, ⟨568, false, (198599/500000)⟩, ⟨237, true, (186803/500000)⟩, ⟨346, true, (121551/1000000)⟩, ⟨347, true, (50089/250000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 3, [75, 71, 24, 34, 48], ⟨28, true, (120357/1000000)⟩⟩, ⟨.polynomial 69, [33, 72, 35, 32, 49], ⟨18, true, (129527/1000000)⟩⟩, ⟨.polynomial 5, [77, 35, 75, 70, 47], ⟨38, true, (12557/125000)⟩⟩, ⟨.polynomial 48, [24, 36, 71, 64, 48], ⟨138, true, (139791/1000000)⟩⟩, ⟨.polynomial 49, [68, 0, 66, 65, 24], ⟨358, true, (14327/125000)⟩⟩, ⟨.polynomial 51, [8, 5, 72, 69, 25], ⟨245, true, (116207/500000)⟩⟩, ⟨.polynomial 8, [79, 71, 78, 8, 55], ⟨357, true, (31927/200000)⟩⟩, ⟨.polynomial 53, [38, 0, 79, 68, 55], ⟨157, true, (19037/200000)⟩⟩]
def state54 : List Endpoint := [⟨157, true, (19037/200000)⟩, ⟨357, true, (31927/200000)⟩, ⟨245, true, (116207/500000)⟩, ⟨358, true, (14327/125000)⟩, ⟨138, true, (139791/1000000)⟩, ⟨38, true, (12557/125000)⟩, ⟨18, true, (129527/1000000)⟩, ⟨28, true, (120357/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 54, [82, 9, 78, 29, 49], ⟨13, true, (73151/500000)⟩⟩, ⟨.polynomial 10, [83, 39, 79, 76, 50], ⟨14, true, (138007/1000000)⟩⟩, ⟨.polynomial 11, [1, 62, 80, 71, 49], ⟨15, true, (115863/1000000)⟩⟩, ⟨.polynomial 13, [74, 63, 12, 11, 51], ⟨149, true, (194451/1000000)⟩⟩, ⟨.polynomial 55, [22, 70, 81, 40, 16], ⟨36, true, (62327/500000)⟩⟩, ⟨.polynomial 56, [34, 85, 35, 37, 18, 2, 61], ⟨127, true, (49303/200000)⟩⟩, ⟨.polynomial 57, [22, 11, 73, 85, 7, 83, 30], ⟨356, true, (18357/125000)⟩⟩, ⟨.polynomial 16, [75, 41, 74, 82, 37, 81, 61], ⟨167, true, (159799/1000000)⟩⟩]
def state55 : List Endpoint := [⟨167, true, (159799/1000000)⟩, ⟨356, true, (18357/125000)⟩, ⟨127, true, (49303/200000)⟩, ⟨36, true, (62327/500000)⟩, ⟨149, true, (194451/1000000)⟩, ⟨15, true, (115863/1000000)⟩, ⟨14, true, (138007/1000000)⟩, ⟨13, true, (73151/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 58, [80, 2, 16, 21, 79, 81, 56], ⟨247, true, (213799/1000000)⟩⟩, ⟨.polynomial 59, [11, 77, 31, 38, 83, 78, 37], ⟨256, true, (185479/1000000)⟩⟩, ⟨.polynomial 21, [42, 71, 83, 8, 90, 85, 56], ⟨27, true, (216713/1000000)⟩⟩, ⟨.polynomial 68, [43, 32, 90, 85, 18, 33, 61], ⟨46, true, (88147/500000)⟩⟩, ⟨.polynomial 70, [9, 38, 18, 75, 91, 73, 57], ⟨47, true, (29497/250000)⟩⟩, ⟨.polynomial 61, [16, 30, 92, 80, 18, 29, 69], ⟨678, true, (13721/125000)⟩⟩, ⟨.polynomial 62, [97, 34, 24, 91, 46, 80, 70], ⟨268, true, (57691/500000)⟩⟩, ⟨.polynomial 25, [4, 95, 88], ⟨25, true, (402713/1000000)⟩⟩]
def state56 : List Endpoint := [⟨25, true, (402713/1000000)⟩, ⟨268, true, (57691/500000)⟩, ⟨678, true, (13721/125000)⟩, ⟨47, true, (29497/250000)⟩, ⟨46, true, (88147/500000)⟩, ⟨27, true, (216713/1000000)⟩, ⟨256, true, (185479/1000000)⟩, ⟨247, true, (213799/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨25, true, (402713/1000000)⟩, ⟨268, true, (57691/500000)⟩, ⟨678, true, (13721/125000)⟩, ⟨47, true, (29497/250000)⟩, ⟨46, true, (88147/500000)⟩, ⟨27, true, (216713/1000000)⟩, ⟨256, true, (185479/1000000)⟩, ⟨247, true, (213799/1000000)⟩, ⟨167, true, (159799/1000000)⟩, ⟨356, true, (18357/125000)⟩, ⟨127, true, (49303/200000)⟩, ⟨36, true, (62327/500000)⟩, ⟨149, true, (194451/1000000)⟩, ⟨15, true, (115863/1000000)⟩, ⟨13, true, (73151/500000)⟩, ⟨157, true, (19037/200000)⟩, ⟨358, true, (14327/125000)⟩, ⟨38, true, (12557/125000)⟩, ⟨139, true, (425521/1000000)⟩, ⟨234, true, (350153/1000000)⟩, ⟨237, true, (186803/500000)⟩, ⟨67, true, (18151/100000)⟩, ⟨56, true, (385573/1000000)⟩, ⟨236, true, (67801/500000)⟩, ⟨568, true, (21183/100000)⟩, ⟨468, true, (32079/200000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (823020999341/1000000000000)⟩, ⟨145, false, (57829/125000)⟩, ⟨139, false, (42155301333/62500000000)⟩, ⟨135, false, (872319/1000000)⟩, ⟨129, false, (492948375129/1000000000000)⟩, ⟨258, false, (824486160723/1000000000000)⟩, ⟨125, false, (815365499247/1000000000000)⟩, ⟨248, false, (159560157749/250000000000)⟩, ⟨235, false, (748573/1000000)⟩, ⟨234, false, (638235585519/1000000000000)⟩, ⟨58, false, (875771/1000000)⟩, ⟨35, false, (872319/1000000)⟩, ⟨25, false, (676817293991/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67171/125000)⟩, ⟨345, true, (127681/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (67171/125000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 21, 25, 27, 29, 33, 34, 35, 36, 37, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 63, [11, 21, 49], ⟨37, true, (99791/250000)⟩⟩, ⟨.polynomial 26, [4, 63, 46], ⟨45, true, (75997/250000)⟩⟩, ⟨.polynomial 27, [6, 61, 27], ⟨48, true, (429689/1000000)⟩⟩, ⟨.polynomial 64, [24, 62, 5], ⟨78, true, (192139/500000)⟩⟩, ⟨.polynomial 30, [27, 10, 13], ⟨235, true, (467937/1000000)⟩⟩, ⟨.polynomial 65, [61, 6, 30], ⟨248, true, (368777/1000000)⟩⟩, ⟨.polynomial 32, [12, 7, 30], ⟨258, true, (512691/1000000)⟩⟩, ⟨.polynomial 34, [57, 56, 15], ⟨137, true, (345799/1000000)⟩⟩]
def state57 : List Endpoint := [⟨137, true, (345799/1000000)⟩, ⟨258, true, (512691/1000000)⟩, ⟨248, true, (368777/1000000)⟩, ⟨235, true, (467937/1000000)⟩, ⟨78, true, (192139/500000)⟩, ⟨48, true, (429689/1000000)⟩, ⟨45, true, (75997/250000)⟩, ⟨37, true, (99791/250000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 66, [53, 51, 23], ⟨145, true, (56237/200000)⟩⟩, ⟨.polynomial 36, [28], ⟨123, true, (350153/1000000)⟩⟩, ⟨.polynomial 38, [1], ⟨134, false, (143763/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [50, 66, 73, 16, 74, 6], ⟨357, true, (159659/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [51, 67, 74, 17, 26, 2, 42], ⟨137, false, (70547/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [52, 68, 75, 18, 10, 7, 57], ⟨478, true, (177157/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [53, 69, 76, 19, 75, 7], ⟨578, true, (10363/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [53, 24, 37, 26, 75, 33, 57], ⟨169, true, (239977/1000000)⟩⟩]
def state58 : List Endpoint := [⟨169, true, (239977/1000000)⟩, ⟨578, true, (10363/62500)⟩, ⟨478, true, (177157/1000000)⟩, ⟨137, false, (70547/125000)⟩, ⟨357, true, (159659/1000000)⟩, ⟨134, false, (143763/200000)⟩, ⟨123, true, (350153/1000000)⟩, ⟨145, true, (56237/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [54, 4, 78, 15, 54], ⟨37, false, (30983/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [55, 5, 79, 16, 34, 54], ⟨78, false, (611403/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [56, 6, 80, 17, 31, 69], ⟨157, true, (19039/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [57, 7, 81, 18, 79, 37, 61], ⟨179, true, (2569/20000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [3, 69, 41, 31, 18, 74, 65], ⟨456, true, (16853/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [4, 70, 42, 32, 18, 73, 7], ⟨468, true, (8023/50000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [5, 71, 43, 33, 83, 38, 7], ⟨568, true, (211869/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [5, 25, 82, 44, 88, 43, 81], ⟨236, true, (67841/500000)⟩⟩]
def state59 : List Endpoint := [⟨236, true, (67841/500000)⟩, ⟨568, true, (211869/1000000)⟩, ⟨468, true, (8023/50000)⟩, ⟨456, true, (16853/125000)⟩, ⟨179, true, (2569/20000)⟩, ⟨157, true, (19039/200000)⟩, ⟨78, false, (611403/1000000)⟩, ⟨37, false, (30983/50000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [58, 2, 25, 80, 24, 22, 85], ⟨56, true, (192819/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [59, 3, 26, 81, 30, 28, 21], ⟨67, true, (18161/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [60, 4, 27, 82, 81, 71, 11], ⟨567, true, (103609/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [60, 8, 37, 82, 46, 81, 80], ⟨347, true, (200383/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [15, 36, 77, 78, 81, 0], ⟨346, true, (121569/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [57, 10, 72, 74, 48, 24, 19], ⟨237, true, (37383/100000)⟩⟩, ⟨.polynomial 40, [67, 5, 89], ⟨568, false, (397133/1000000)⟩⟩, ⟨.polynomial 41, [7, 87, 2], ⟨234, true, (350251/1000000)⟩⟩]
def state60 : List Endpoint := [⟨234, true, (350251/1000000)⟩, ⟨568, false, (397133/1000000)⟩, ⟨237, true, (37383/100000)⟩, ⟨346, true, (121569/1000000)⟩, ⟨347, true, (200383/1000000)⟩, ⟨567, true, (103609/1000000)⟩, ⟨67, true, (18161/100000)⟩, ⟨56, true, (192819/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 42, [8, 38, 41], ⟨235, true, (468017/1000000)⟩⟩, ⟨.polynomial 71, [88, 43, 14], ⟨125, true, (43471/100000)⟩⟩, ⟨.polynomial 47, [84, 81, 18], ⟨139, true, (425977/1000000)⟩⟩, ⟨.polynomial 67, [80, 78, 16], ⟨145, true, (56239/200000)⟩⟩, ⟨.polynomial 3, [101, 97, 36, 53, 74], ⟨28, true, (24073/200000)⟩⟩, ⟨.polynomial 69, [51, 98, 54, 50, 75], ⟨18, true, (129737/1000000)⟩⟩, ⟨.polynomial 5, [103, 54, 101, 96, 73], ⟨38, true, (100459/1000000)⟩⟩, ⟨.polynomial 48, [29, 55, 97, 90, 74], ⟨138, true, (17479/125000)⟩⟩]
def state61 : List Endpoint := [⟨138, true, (17479/125000)⟩, ⟨38, true, (100459/1000000)⟩, ⟨18, true, (129737/1000000)⟩, ⟨28, true, (24073/200000)⟩, ⟨145, true, (56239/200000)⟩, ⟨139, true, (425977/1000000)⟩, ⟨125, true, (43471/100000)⟩, ⟨235, true, (468017/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨138, true, (17479/125000)⟩, ⟨38, true, (100459/1000000)⟩, ⟨18, true, (129737/1000000)⟩, ⟨28, true, (24073/200000)⟩, ⟨145, true, (56239/200000)⟩, ⟨139, true, (425977/1000000)⟩, ⟨125, true, (43471/100000)⟩, ⟨235, true, (468017/1000000)⟩, ⟨234, true, (350251/1000000)⟩, ⟨568, false, (397133/1000000)⟩, ⟨237, true, (37383/100000)⟩, ⟨567, true, (103609/1000000)⟩, ⟨67, true, (18161/100000)⟩, ⟨56, true, (192819/500000)⟩, ⟨236, true, (67841/500000)⟩, ⟨568, true, (211869/1000000)⟩, ⟨468, true, (8023/50000)⟩, ⟨456, true, (16853/125000)⟩, ⟨179, true, (2569/20000)⟩, ⟨78, false, (611403/1000000)⟩, ⟨478, true, (177157/1000000)⟩, ⟨134, false, (143763/200000)⟩, ⟨123, true, (350153/1000000)⟩, ⟨137, true, (345799/1000000)⟩, ⟨25, true, (402713/1000000)⟩, ⟨247, true, (213799/1000000)⟩, ⟨356, true, (18357/125000)⟩, ⟨149, true, (194451/1000000)⟩, ⟨15, true, (115863/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (823020999341/1000000000000)⟩, ⟨145, false, (57829/125000)⟩, ⟨139, false, (42155301333/62500000000)⟩, ⟨135, false, (872319/1000000)⟩, ⟨129, false, (492948375129/1000000000000)⟩, ⟨258, false, (824486160723/1000000000000)⟩, ⟨125, false, (815365499247/1000000000000)⟩, ⟨248, false, (159560157749/250000000000)⟩, ⟨235, false, (748573/1000000)⟩, ⟨234, false, (638235585519/1000000000000)⟩, ⟨58, false, (875771/1000000)⟩, ⟨35, false, (872319/1000000)⟩, ⟨25, false, (676817293991/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67171/125000)⟩, ⟨345, true, (127681/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (67171/125000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 22, 26, 29, 30, 32, 40, 47, 49, 52, 53, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 49, [57, 0, 55, 54, 21], ⟨358, true, (114627/1000000)⟩⟩, ⟨.polynomial 51, [9, 5, 61, 58, 22], ⟨245, true, (116233/500000)⟩⟩, ⟨.polynomial 8, [68, 60, 67, 9, 44], ⟨357, true, (15967/100000)⟩⟩, ⟨.polynomial 53, [31, 0, 68, 57, 44], ⟨157, true, (23799/250000)⟩⟩, ⟨.polynomial 54, [71, 9, 67, 26, 38], ⟨13, true, (5857/40000)⟩⟩, ⟨.polynomial 10, [72, 32, 68, 65, 39], ⟨14, true, (27613/200000)⟩⟩, ⟨.polynomial 11, [1, 51, 69, 60, 38], ⟨15, true, (2897/25000)⟩⟩, ⟨.polynomial 13, [63, 52, 12, 11, 40], ⟨149, true, (38921/200000)⟩⟩]
def state62 : List Endpoint := [⟨149, true, (38921/200000)⟩, ⟨15, true, (2897/25000)⟩, ⟨14, true, (27613/200000)⟩, ⟨13, true, (5857/40000)⟩, ⟨157, true, (23799/250000)⟩, ⟨357, true, (15967/100000)⟩, ⟨245, true, (116233/500000)⟩, ⟨358, true, (114627/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 55, [21, 59, 70, 34, 17], ⟨36, true, (62349/500000)⟩⟩, ⟨.polynomial 56, [31, 74, 32, 33, 19, 2, 50], ⟨127, true, (246631/1000000)⟩⟩, ⟨.polynomial 57, [21, 11, 62, 74, 7, 72, 29], ⟨356, true, (73437/500000)⟩⟩, ⟨.polynomial 16, [64, 36, 63, 71, 34, 70, 50], ⟨167, true, (159843/1000000)⟩⟩, ⟨.polynomial 59, [10, 65, 29, 34, 71, 66, 33], ⟨256, true, (185541/1000000)⟩⟩, ⟨.polynomial 21, [37, 59, 71, 7, 78, 73, 44], ⟨27, true, (54183/250000)⟩⟩, ⟨.polynomial 68, [38, 30, 78, 73, 17, 31, 49], ⟨46, true, (176339/1000000)⟩⟩, ⟨.polynomial 70, [8, 35, 17, 63, 79, 61, 45], ⟨47, true, (14753/125000)⟩⟩]
def state63 : List Endpoint := [⟨47, true, (14753/125000)⟩, ⟨46, true, (176339/1000000)⟩, ⟨27, true, (54183/250000)⟩, ⟨256, true, (185541/1000000)⟩, ⟨167, true, (159843/1000000)⟩, ⟨356, true, (73437/500000)⟩, ⟨127, true, (246631/1000000)⟩, ⟨36, true, (62349/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 61, [15, 28, 80, 68, 17, 27, 57], ⟨678, true, (21957/200000)⟩⟩, ⟨.polynomial 62, [85, 32, 24, 79, 41, 68, 58], ⟨268, true, (57709/500000)⟩⟩, ⟨.polynomial 72, [25, 36, 24, 67, 40, 62, 51], ⟨279, true, (9537/62500)⟩⟩, ⟨.polynomial 25, [5, 84, 77], ⟨25, true, (100683/250000)⟩⟩, ⟨.polynomial 63, [11, 32, 72], ⟨37, true, (99827/250000)⟩⟩, ⟨.polynomial 26, [5, 86, 69], ⟨45, true, (38003/125000)⟩⟩, ⟨.polynomial 27, [7, 84, 38], ⟨48, true, (429799/1000000)⟩⟩, ⟨.polynomial 64, [35, 85, 6], ⟨78, true, (76879/200000)⟩⟩]
def state64 : List Endpoint := [⟨78, true, (76879/200000)⟩, ⟨48, true, (429799/1000000)⟩, ⟨45, true, (38003/125000)⟩, ⟨37, true, (99827/250000)⟩, ⟨25, true, (100683/250000)⟩, ⟨279, true, (9537/62500)⟩, ⟨268, true, (57709/500000)⟩, ⟨678, true, (21957/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 30, [38, 11, 13], ⟨235, true, (468097/1000000)⟩⟩, ⟨.polynomial 65, [84, 7, 41], ⟨248, true, (184439/500000)⟩⟩, ⟨.polynomial 32, [13, 8, 41], ⟨258, true, (128207/250000)⟩⟩, ⟨.polynomial 73, [85, 8, 71], ⟨259, true, (10581/31250)⟩⟩, ⟨.polynomial 66, [76, 74, 24], ⟨145, true, (70299/250000)⟩⟩, ⟨.polynomial 36, [37], ⟨123, true, (350251/1000000)⟩⟩, ⟨.polynomial 38, [1], ⟨134, false, (179701/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [73, 89, 96, 17, 97, 6], ⟨357, true, (159681/1000000)⟩⟩]
def state65 : List Endpoint := [⟨357, true, (159681/1000000)⟩, ⟨134, false, (179701/250000)⟩, ⟨123, true, (350251/1000000)⟩, ⟨145, true, (70299/250000)⟩, ⟨259, true, (10581/31250)⟩, ⟨258, true, (128207/250000)⟩, ⟨248, true, (184439/500000)⟩, ⟨235, true, (468097/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨357, true, (159681/1000000)⟩, ⟨134, false, (179701/250000)⟩, ⟨123, true, (350251/1000000)⟩, ⟨259, true, (10581/31250)⟩, ⟨258, true, (128207/250000)⟩, ⟨248, true, (184439/500000)⟩, ⟨78, true, (76879/200000)⟩, ⟨48, true, (429799/1000000)⟩, ⟨45, true, (38003/125000)⟩, ⟨37, true, (99827/250000)⟩, ⟨25, true, (100683/250000)⟩, ⟨268, true, (57709/500000)⟩, ⟨678, true, (21957/200000)⟩, ⟨47, true, (14753/125000)⟩, ⟨27, true, (54183/250000)⟩, ⟨256, true, (185541/1000000)⟩, ⟨167, true, (159843/1000000)⟩, ⟨356, true, (73437/500000)⟩, ⟨127, true, (246631/1000000)⟩, ⟨36, true, (62349/500000)⟩, ⟨149, true, (38921/200000)⟩, ⟨15, true, (2897/25000)⟩, ⟨13, true, (5857/40000)⟩, ⟨358, true, (114627/1000000)⟩, ⟨38, true, (100459/1000000)⟩, ⟨139, true, (425977/1000000)⟩, ⟨234, true, (350251/1000000)⟩, ⟨237, true, (37383/100000)⟩, ⟨67, true, (18161/100000)⟩, ⟨56, true, (192819/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (57829/125000)⟩, ⟨135, false, (872319/1000000)⟩, ⟨129, false, (492948375129/1000000000000)⟩, ⟨258, false, (824486160723/1000000000000)⟩, ⟨125, false, (815365499247/1000000000000)⟩, ⟨248, false, (159560157749/250000000000)⟩, ⟨235, false, (748573/1000000)⟩, ⟨58, false, (875771/1000000)⟩, ⟨35, false, (872319/1000000)⟩, ⟨25, false, (676817293991/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67171/125000)⟩, ⟨345, true, (127681/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (67171/125000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 31, 33, 37, 40, 42, 44, 45, 61, 63, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [40, 55, 62, 14, 22, 2, 32], ⟨137, false, (112869/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [41, 56, 63, 15, 8, 6, 46], ⟨478, true, (88593/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [42, 57, 64, 16, 63, 6], ⟨578, true, (165827/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [42, 20, 32, 22, 63, 28, 46], ⟨169, true, (240203/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [43, 4, 66, 13, 43], ⟨37, false, (309819/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [44, 5, 67, 14, 29, 43], ⟨78, false, (30569/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [45, 6, 68, 15, 27, 57], ⟨157, true, (95201/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [2, 56, 35, 26, 15, 61, 53], ⟨456, true, (33709/250000)⟩⟩]
def state66 : List Endpoint := [⟨456, true, (33709/250000)⟩, ⟨157, true, (95201/1000000)⟩, ⟨78, false, (30569/50000)⟩, ⟨37, false, (309819/500000)⟩, ⟨169, true, (240203/1000000)⟩, ⟨578, true, (165827/1000000)⟩, ⟨478, true, (88593/500000)⟩, ⟨137, false, (112869/200000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [3, 57, 36, 27, 15, 60, 6], ⟨468, true, (160491/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [4, 58, 37, 28, 70, 32, 6], ⟨568, true, (211887/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [4, 22, 69, 38, 75, 37, 68], ⟨236, true, (67859/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [47, 2, 22, 67, 21, 19, 72], ⟨56, true, (385669/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [48, 3, 23, 68, 26, 25, 18], ⟨67, true, (90829/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [49, 4, 24, 69, 68, 59, 10], ⟨567, true, (103611/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [49, 7, 32, 69, 40, 68, 67], ⟨347, true, (50099/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [14, 31, 64, 65, 68, 0], ⟨346, true, (60789/500000)⟩⟩]
def state67 : List Endpoint := [⟨346, true, (60789/500000)⟩, ⟨347, true, (50099/250000)⟩, ⟨567, true, (103611/1000000)⟩, ⟨67, true, (90829/500000)⟩, ⟨56, true, (385669/1000000)⟩, ⟨236, true, (67859/500000)⟩, ⟨568, true, (211887/1000000)⟩, ⟨468, true, (160491/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 40, [54, 4, 75], ⟨568, false, (198551/500000)⟩⟩, ⟨.polynomial 41, [6, 73, 1], ⟨234, true, (43787/125000)⟩⟩, ⟨.polynomial 42, [7, 33, 35], ⟨235, true, (468133/1000000)⟩⟩, ⟨.polynomial 47, [69, 66, 15], ⟨139, true, (426203/1000000)⟩⟩, ⟨.polynomial 67, [66, 64, 13], ⟨145, true, (281201/1000000)⟩⟩, ⟨.polynomial 74, [7, 63, 62], ⟨569, true, (289611/1000000)⟩⟩, ⟨.polynomial 3, [87, 83, 32, 46, 61], ⟨28, true, (7523/62500)⟩⟩, ⟨.polynomial 5, [88, 46, 86, 81, 60], ⟨38, true, (5023/50000)⟩⟩]
def state68 : List Endpoint := [⟨38, true, (5023/50000)⟩, ⟨28, true, (7523/62500)⟩, ⟨569, true, (289611/1000000)⟩, ⟨145, true, (281201/1000000)⟩, ⟨139, true, (426203/1000000)⟩, ⟨235, true, (468133/1000000)⟩, ⟨234, true, (43787/125000)⟩, ⟨568, false, (198551/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨38, true, (5023/50000)⟩, ⟨28, true, (7523/62500)⟩, ⟨569, true, (289611/1000000)⟩, ⟨145, true, (281201/1000000)⟩, ⟨139, true, (426203/1000000)⟩, ⟨235, true, (468133/1000000)⟩, ⟨234, true, (43787/125000)⟩, ⟨568, false, (198551/500000)⟩, ⟨567, true, (103611/1000000)⟩, ⟨67, true, (90829/500000)⟩, ⟨56, true, (385669/1000000)⟩, ⟨236, true, (67859/500000)⟩, ⟨568, true, (211887/1000000)⟩, ⟨468, true, (160491/1000000)⟩, ⟨456, true, (33709/250000)⟩, ⟨78, false, (30569/50000)⟩, ⟨134, false, (179701/250000)⟩, ⟨123, true, (350251/1000000)⟩, ⟨259, true, (10581/31250)⟩, ⟨25, true, (100683/250000)⟩, ⟨356, true, (73437/500000)⟩, ⟨149, true, (38921/200000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (57829/125000)⟩, ⟨135, false, (872319/1000000)⟩, ⟨129, false, (492948375129/1000000000000)⟩, ⟨258, false, (824486160723/1000000000000)⟩, ⟨248, false, (159560157749/250000000000)⟩, ⟨35, false, (872319/1000000)⟩, ⟨25, false, (676817293991/1000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (67171/125000)⟩, ⟨345, true, (127681/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (67171/125000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 18, 25, 26, 27, 34, 41, 44, 54, 55, 56, 57, 58, 60, 63, 64, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 51, [6, 3, 44, 41, 16], ⟨245, true, (23249/100000)⟩⟩, ⟨.polynomial 8, [51, 43, 50, 6, 30], ⟨357, true, (79843/500000)⟩⟩, ⟨.polynomial 10, [53, 23, 49, 46, 27], ⟨14, true, (69047/500000)⟩⟩, ⟨.polynomial 13, [43, 33, 7, 6, 27], ⟨149, true, (4867/25000)⟩⟩, ⟨.polynomial 55, [14, 39, 50, 24, 11], ⟨36, true, (124719/1000000)⟩⟩, ⟨.polynomial 57, [13, 5, 41, 53, 3, 51, 20], ⟨356, true, (146883/1000000)⟩⟩, ⟨.polynomial 59, [5, 43, 20, 23, 49, 44, 22], ⟨256, true, (46393/250000)⟩⟩, ⟨.polynomial 75, [0, 11, 9, 24, 25, 44, 31], ⟨269, true, (243049/1000000)⟩⟩]
def state69 : List Endpoint := [⟨269, true, (243049/1000000)⟩, ⟨256, true, (46393/250000)⟩, ⟨356, true, (146883/1000000)⟩, ⟨36, true, (124719/1000000)⟩, ⟨149, true, (4867/25000)⟩, ⟨14, true, (69047/500000)⟩, ⟨357, true, (79843/500000)⟩, ⟨245, true, (23249/100000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 21, [27, 39, 50, 5, 57, 52, 31], ⟨27, true, (108371/500000)⟩⟩, ⟨.polynomial 68, [28, 22, 57, 52, 10, 23, 35], ⟨46, true, (4409/25000)⟩⟩, ⟨.polynomial 62, [62, 22, 15, 56, 29, 45, 38], ⟨268, true, (57717/500000)⟩⟩, ⟨.polynomial 63, [6, 20, 47], ⟨37, true, (399377/1000000)⟩⟩, ⟨.polynomial 27, [2, 58, 25], ⟨48, true, (429851/1000000)⟩⟩, ⟨.polynomial 30, [24, 6, 7], ⟨235, true, (468173/1000000)⟩⟩, ⟨.polynomial 76, [25, 6, 48], ⟨239, true, (471767/1000000)⟩⟩, ⟨.polynomial 65, [58, 4, 28], ⟨248, true, (14757/40000)⟩⟩]
def state70 : List Endpoint := [⟨248, true, (14757/40000)⟩, ⟨239, true, (471767/1000000)⟩, ⟨235, true, (468173/1000000)⟩, ⟨48, true, (429851/1000000)⟩, ⟨37, true, (399377/1000000)⟩, ⟨268, true, (57717/500000)⟩, ⟨46, true, (4409/25000)⟩, ⟨27, true, (108371/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨248, true, (14757/40000)⟩, ⟨239, true, (471767/1000000)⟩, ⟨235, true, (468173/1000000)⟩, ⟨48, true, (429851/1000000)⟩, ⟨37, true, (399377/1000000)⟩, ⟨268, true, (57717/500000)⟩, ⟨27, true, (108371/500000)⟩, ⟨256, true, (46393/250000)⟩, ⟨36, true, (124719/1000000)⟩, ⟨149, true, (4867/25000)⟩, ⟨569, true, (289611/1000000)⟩, ⟨145, true, (281201/1000000)⟩, ⟨139, true, (426203/1000000)⟩, ⟨67, true, (90829/500000)⟩, ⟨568, true, (211887/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨248, false, (159560157749/250000000000)⟩, ⟨35, false, (872319/1000000)⟩, ⟨25, false, (676817293991/1000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 7, 9, 11, 12, 18, 19, 20, 25, 28, 38, 43, 44, 45, 46, 47, 48, 49, 50, 52, 55, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 32, [7, 5, 14], ⟨258, true, (512893/1000000)⟩⟩, ⟨.polynomial 38, [12], ⟨134, false, (718799/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [20, 28, 34, 8, 35, 4], ⟨357, true, (159691/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [21, 29, 35, 9, 6, 3, 24], ⟨478, true, (443/2500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [22, 30, 36, 10, 35, 3], ⟨578, true, (41459/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [22, 2, 37, 9, 22], ⟨37, false, (154907/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [23, 3, 38, 10, 36, 18, 25], ⟨179, true, (128523/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [1, 31, 20, 15, 10, 32, 3], ⟨468, true, (32101/200000)⟩⟩]
def state71 : List Endpoint := [⟨468, true, (32101/200000)⟩, ⟨179, true, (128523/1000000)⟩, ⟨37, false, (154907/250000)⟩, ⟨578, true, (41459/250000)⟩, ⟨478, true, (443/2500)⟩, ⟨357, true, (159691/1000000)⟩, ⟨134, false, (718799/1000000)⟩, ⟨258, true, (512893/1000000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [24, 0, 13, 35, 34, 30, 3], ⟨567, true, (103613/1000000)⟩⟩]
def state72 : List Endpoint := [⟨567, true, (103613/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-429851/1000000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[1]), ((-468173/1000000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-471767/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [((-347/500),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor5 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((718799/1000000),[])]
def factor6 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-4867/25000),[])]
def factor7 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-289611/1000000),[])]
def factor8 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-103613/1000000),[])]
def factor9 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-159691/1000000),[])]
def factor10 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[5]),(-1,[3])]
def factor16 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]),(-1,[3])]
def factor22 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
def factor23 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-128523/1000000),[])]
def factor29 : Polynomial := [(1,[2]),(-1,[4])]
def factor30 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state72, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (429851/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((429851/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (468173/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((468173/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (471767/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((471767/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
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
  · have he := hb (⟨134, false, (718799/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((718799/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (4867/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((4867/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (289611/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((289611/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (103613/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((103613/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (159691/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((159691/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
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
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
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
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (128523/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((128523/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((31203/250000),(571901/1000000)), ((30983/250000),(397323/1000000)), ((595699/1000000),(868957/1000000)), ((274533/500000),(834493/1000000)), ((550237/1000000),(868957/1000000)), ((274533/500000),(218793/250000)), ((116007/250000),(695441/1000000)), ((217801/1000000),(439619/1000000)), ((76683/250000),(354697/500000)), ((320779/500000),(220/251)), ((191877/250000),1), ((24961/200000),(81027/200000)), ((30983/250000),(498951/1000000)), ((372649/500000),1)]

def box0 : Box := [((124229/1000000),(573551/1000000)), ((61873/500000),(50069/125000)), ((595513/1000000),(872319/1000000)), ((273833/500000),(852603/1000000)), ((3417/6250),(872319/1000000)), ((67171/125000),(875767/1000000)), ((228017/500000),(699377/1000000)), ((108599/500000),(114557/250000)), ((144657/500000),(714963/1000000)), ((19681/31250),(220/251)), ((381763/500000),1), ((124229/1000000),(13211/31250)), ((61873/500000),(100833/200000)), ((182557/250000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(273833/500000)⟩, ⟨0,11,false,(13211/31250)⟩, ⟨1,1,false,(202073/500000)⟩, ⟨1,2,true,(591919/1000000)⟩, ⟨2,1,false,(50069/125000)⟩, ⟨2,2,true,(595513/1000000)⟩, ⟨3,10,true,(381763/500000)⟩, ⟨4,4,true,(3417/6250)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((124229/1000000),(573551/1000000)), ((61873/500000),(50069/125000)), ((595513/1000000),(872319/1000000)), ((273833/500000),(52627/62500)), ((3417/6250),(872319/1000000)), ((67171/125000),(875767/1000000)), ((228017/500000),(699377/1000000)), ((217229/1000000),(114557/250000)), ((14737/50000),(178157/250000)), ((633347/1000000),(220/251)), ((381763/500000),1), ((124229/1000000),(13211/31250)), ((61873/500000),(31397/62500)), ((366661/500000),1)]
def cutGroup1 : List Cut := [⟨5,3,false,(52627/62500)⟩, ⟨6,13,true,(366661/500000)⟩, ⟨7,12,false,(31397/62500)⟩, ⟨8,8,false,(22271/31250)⟩, ⟨9,8,false,(178157/250000)⟩, ⟨10,9,true,(633347/1000000)⟩, ⟨11,8,true,(14737/50000)⟩, ⟨12,7,true,(217229/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((124229/1000000),(573551/1000000)), ((61873/500000),(50069/125000)), ((595513/1000000),(435219/500000)), ((273833/500000),(52627/62500)), ((3417/6250),(435219/500000)), ((273833/500000),(875451/1000000)), ((1841/4000),(87369/125000)), ((217229/1000000),(447017/1000000)), ((14737/50000),(178157/250000)), ((633347/1000000),(220/251)), ((381763/500000),1), ((124229/1000000),(13211/31250)), ((61899/500000),(31397/62500)), ((366661/500000),1)]
def cutGroup2 : List Cut := [⟨13,6,true,(1841/4000)⟩, ⟨13,7,false,(447017/1000000)⟩, ⟨14,6,false,(87369/125000)⟩, ⟨15,5,true,(273833/500000)⟩, ⟨16,2,false,(435219/500000)⟩, ⟨17,4,false,(435219/500000)⟩, ⟨18,5,false,(875451/1000000)⟩, ⟨19,12,true,(61899/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((62279/500000),(572629/1000000)), ((30963/250000),(50069/125000)), ((595513/1000000),(435219/500000)), ((109667/200000),(52627/62500)), ((273833/500000),(435219/500000)), ((273833/500000),(875451/1000000)), ((1841/4000),(87369/125000)), ((217229/1000000),(447017/1000000)), ((14737/50000),(178157/250000)), ((633347/1000000),(220/251)), ((381763/500000),1), ((124229/1000000),(412181/1000000)), ((30963/250000),(31397/62500)), ((366661/500000),1)]
def cutGroup3 : List Cut := [⟨20,1,true,(61899/500000)⟩, ⟨21,4,true,(273833/500000)⟩, ⟨22,0,false,(572629/1000000)⟩, ⟨23,0,true,(62279/500000)⟩, ⟨24,1,true,(30963/250000)⟩, ⟨0,3,true,(109667/200000)⟩, ⟨0,11,false,(412181/1000000)⟩, ⟨25,12,true,(30963/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((62279/500000),(572629/1000000)), ((30963/250000),(398671/1000000)), ((595619/1000000),(870377/1000000)), ((109667/200000),(417493/500000)), ((548717/1000000),(435219/500000)), ((273833/500000),(875451/1000000)), ((1841/4000),(87369/125000)), ((217229/1000000),(447017/1000000)), ((14737/50000),(178157/250000)), ((633347/1000000),(220/251)), ((11967/15625),1), ((124567/1000000),(412181/1000000)), ((30963/250000),(31397/62500)), ((185607/250000),1)]
def cutGroup4 : List Cut := [⟨26,11,true,(124567/1000000)⟩, ⟨2,1,false,(398671/1000000)⟩, ⟨2,2,true,(595619/1000000)⟩, ⟨3,2,false,(870377/1000000)⟩, ⟨3,10,true,(11967/15625)⟩, ⟨4,4,true,(548717/1000000)⟩, ⟨5,3,false,(417493/500000)⟩, ⟨6,13,true,(185607/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((62279/500000),(572629/1000000)), ((30963/250000),(398671/1000000)), ((595619/1000000),(870377/1000000)), ((109667/200000),(417493/500000)), ((548717/1000000),(435219/500000)), ((273833/500000),(875433/1000000)), ((1841/4000),(87369/125000)), ((108781/500000),(447017/1000000)), ((305217/1000000),(35537/50000)), ((640863/1000000),(220/251)), ((11967/15625),1), ((124567/1000000),(412181/1000000)), ((30963/250000),(500457/1000000)), ((742907/1000000),1)]
def cutGroup5 : List Cut := [⟨27,5,false,(875433/1000000)⟩, ⟨7,12,false,(500457/1000000)⟩, ⟨28,13,true,(742907/1000000)⟩, ⟨8,8,false,(355507/500000)⟩, ⟨9,8,false,(35537/50000)⟩, ⟨10,9,true,(640863/1000000)⟩, ⟨11,8,true,(305217/1000000)⟩, ⟨12,7,true,(108781/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((124577/1000000),(572629/1000000)), ((30963/250000),(398671/1000000)), ((595619/1000000),(86909/100000)), ((109667/200000),(417493/500000)), ((548717/1000000),(870377/1000000)), ((109667/200000),(875433/1000000)), ((231759/500000),(696897/1000000)), ((108781/500000),(88387/200000)), ((305217/1000000),(35537/50000)), ((640863/1000000),(220/251)), ((11967/15625),1), ((124577/1000000),(412181/1000000)), ((30963/250000),(500457/1000000)), ((742907/1000000),1)]
def cutGroup6 : List Cut := [⟨13,6,true,(231759/500000)⟩, ⟨13,7,false,(88387/200000)⟩, ⟨14,6,false,(696897/1000000)⟩, ⟨15,5,true,(109667/200000)⟩, ⟨29,4,false,(870377/1000000)⟩, ⟨30,0,true,(124577/1000000)⟩, ⟨31,11,true,(124577/1000000)⟩, ⟨16,2,false,(86909/100000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((124799/1000000),(571967/1000000)), ((30983/250000),(398671/1000000)), ((595619/1000000),(86909/100000)), ((274533/500000),(417493/500000)), ((548717/1000000),(86909/100000)), ((109667/200000),(109401/125000)), ((231759/500000),(696897/1000000)), ((108781/500000),(88387/200000)), ((305217/1000000),(35537/50000)), ((640863/1000000),(220/251)), ((11967/15625),1), ((124577/1000000),(412181/1000000)), ((24779/200000),(500457/1000000)), ((742907/1000000),1)]
def cutGroup7 : List Cut := [⟨17,4,false,(86909/100000)⟩, ⟨18,5,false,(109401/125000)⟩, ⟨19,12,true,(24779/200000)⟩, ⟨20,1,true,(24779/200000)⟩, ⟨22,0,false,(571967/1000000)⟩, ⟨23,0,true,(124799/1000000)⟩, ⟨24,1,true,(30983/250000)⟩, ⟨0,3,true,(274533/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((124799/1000000),(571967/1000000)), ((30983/250000),(397323/1000000)), ((595699/1000000),(108631/125000)), ((274533/500000),(417493/500000)), ((550237/1000000),(86909/100000)), ((109667/200000),(109401/125000)), ((231759/500000),(696897/1000000)), ((108781/500000),(88387/200000)), ((305217/1000000),(35537/50000)), ((640863/1000000),(220/251)), ((191877/250000),1), ((24961/200000),(81027/200000)), ((30983/250000),(500457/1000000)), ((742907/1000000),1)]
def cutGroup8 : List Cut := [⟨0,11,false,(81027/200000)⟩, ⟨25,12,true,(30983/250000)⟩, ⟨26,11,true,(24961/200000)⟩, ⟨2,1,false,(397323/1000000)⟩, ⟨2,2,true,(595699/1000000)⟩, ⟨3,2,false,(108631/125000)⟩, ⟨3,10,true,(191877/250000)⟩, ⟨4,4,true,(550237/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((124799/1000000),(571967/1000000)), ((30983/250000),(397323/1000000)), ((595699/1000000),(108631/125000)), ((274533/500000),(834493/1000000)), ((550237/1000000),(86909/100000)), ((109667/200000),(175039/200000)), ((231759/500000),(696897/1000000)), ((108781/500000),(88387/200000)), ((305217/1000000),(354697/500000)), ((320779/500000),(220/251)), ((191877/250000),1), ((24961/200000),(81027/200000)), ((30983/250000),(498951/1000000)), ((372649/500000),1)]
def cutGroup9 : List Cut := [⟨5,3,false,(834493/1000000)⟩, ⟨6,13,true,(148621/200000)⟩, ⟨27,5,false,(175039/200000)⟩, ⟨7,12,false,(498951/1000000)⟩, ⟨28,13,true,(372649/500000)⟩, ⟨8,8,false,(709487/1000000)⟩, ⟨9,8,false,(354697/500000)⟩, ⟨10,9,true,(320779/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((31203/250000),(571967/1000000)), ((30983/250000),(397323/1000000)), ((595699/1000000),(108631/125000)), ((274533/500000),(834493/1000000)), ((550237/1000000),(108631/125000)), ((274533/500000),(175039/200000)), ((116007/250000),(695441/1000000)), ((217801/1000000),(439619/1000000)), ((76683/250000),(354697/500000)), ((320779/500000),(220/251)), ((191877/250000),1), ((24961/200000),(81027/200000)), ((30983/250000),(498951/1000000)), ((372649/500000),1)]
def cutGroup10 : List Cut := [⟨11,8,true,(76683/250000)⟩, ⟨12,7,true,(217801/1000000)⟩, ⟨13,6,true,(116007/250000)⟩, ⟨13,7,false,(439619/1000000)⟩, ⟨14,6,false,(695441/1000000)⟩, ⟨15,5,true,(274533/500000)⟩, ⟨29,4,false,(108631/125000)⟩, ⟨30,0,true,(31203/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨16,2,false,(868957/1000000)⟩, ⟨17,4,false,(868957/1000000)⟩, ⟨18,5,false,(218793/250000)⟩, ⟨22,0,false,(571901/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state72, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hCPS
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
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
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
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  exact coordinate_bounds p hbox hs hstate72


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hCPS
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hCPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmmmmpm
