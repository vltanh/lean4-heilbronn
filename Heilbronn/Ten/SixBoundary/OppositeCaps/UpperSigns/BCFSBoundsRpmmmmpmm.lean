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

/-! The scalar contradiction of the BC/FS route BoundsRpmmmmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmmmpmm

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

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (4,6,9) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (6,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb13 := (Bracket.fact (6,8,5) true) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb5
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central false, .hull 4, false, false⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩]) ht5 (by rfl)
  let tb16 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,9) true) :: tb13
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht13 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb17 := (Bracket.fact (0,4,6) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht17 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb18 := (Bracket.fact (5,2,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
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

def seeds : List Endpoint := [⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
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
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 3 4 true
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
    cap_seed hs (0,2,3) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 8 3 5 6 9
def clause : Clause := [[(1,[356, 89]), (-1,[569, 38]), (-1,[369, 58]), (-1,[359, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 3 7 0 5 6 8
def clause : Clause := [[(-1,[56, 378]), (1,[568, 37]), (-1,[68, 357]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 1 9 0 3 5 6
def clause : Clause := [[(1,[35, 169]), (-1,[356, 19]), (-1,[56, 139]), (-1,[36, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C20

namespace C21
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C21

namespace C22
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [[(1,[25, 18]), (-1,[12, 58]), (-1,[28, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (-1,[569, 123]), (1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(-1,[237, 59]), (-1,[379, 25]), (1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause]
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
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    signed_clause hs C20.terms (by simpa [C20.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C21.terms (by
      have h := p.upper_area.1
      norm_num [C21.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C22.terms (by
      have h := p.upper_area.2
      norm_num [C22.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C41.terms (by simpa [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [11, 55, 34], ⟨37, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [67, 58, 65, 63, 14], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [68, 56, 67, 63, 13], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [65, 53, 64, 59, 11], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [70, 39, 2, 53, 15], ⟨123, true, (107401/1000000)⟩⟩, ⟨.polynomial 5, [71, 38, 67, 51, 11], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 6, [68, 48, 61, 55, 19], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 7, [5, 26, 59, 42, 9], ⟨15, true, (21567/200000)⟩⟩]
def state0 : List Endpoint := [⟨15, true, (21567/200000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨123, true, (107401/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨37, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [2, 30, 62, 44, 17], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 9, [26, 3, 36, 63, 41, 59, 16], ⟨356, true, (134179/1000000)⟩⟩, ⟨.polynomial 10, [66, 36, 60, 3, 64, 38, 9], ⟨568, true, (18589/125000)⟩⟩, ⟨.polynomial 11, [76, 32, 53, 71, 66, 56, 12], ⟨27, true, (128681/1000000)⟩⟩, ⟨.polynomial 12, [2, 64, 68, 41, 8, 31, 23], ⟨169, true, (57/500)⟩⟩, ⟨.polynomial 13, [4, 64, 67, 41, 7, 31, 24], ⟨678, true, (47159/500000)⟩⟩, ⟨.polynomial 14, [2, 69, 56], ⟨25, true, (314681/1000000)⟩⟩, ⟨.polynomial 15, [11, 66, 43], ⟨37, true, (289239/1000000)⟩⟩]
def state1 : List Endpoint := [⟨37, true, (289239/1000000)⟩, ⟨25, true, (314681/1000000)⟩, ⟨678, true, (47159/500000)⟩, ⟨169, true, (57/500)⟩, ⟨27, true, (128681/1000000)⟩, ⟨568, true, (18589/125000)⟩, ⟨356, true, (134179/1000000)⟩, ⟨358, true, (97719/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [64, 59, 6], ⟨235, true, (320179/1000000)⟩⟩, ⟨.polynomial 17, [60, 56, 6], ⟨258, true, (41839/125000)⟩⟩, ⟨.polynomial 18, [11, 43, 34], ⟨359, true, (317143/1000000)⟩⟩, ⟨.polynomial 19, [50, 46, 6], ⟨139, true, (3/10)⟩⟩, ⟨.polynomial 20, [12], ⟨13, true, (21567/200000)⟩⟩, ⟨.polynomial 21, [45], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 22, [57], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [37, 67, 82, 86, 36, 33], ⟨56, false, (597/1000)⟩⟩]
def state2 : List Endpoint := [⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (21567/200000)⟩, ⟨139, true, (3/10)⟩, ⟨359, true, (317143/1000000)⟩, ⟨258, true, (41839/125000)⟩, ⟨235, true, (320179/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [37, 66, 79, 12, 90, 35], ⟨37, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [38, 67, 80, 13, 22, 33], ⟨78, false, (626307/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [39, 68, 81, 14, 41, 32], ⟨237, false, (24337/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [40, 69, 82, 15, 41, 32], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [41, 70, 83, 16, 90, 11], ⟨357, true, (136693/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [42, 71, 84, 17, 8, 24, 33], ⟨137, false, (152803/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [43, 72, 85, 18, 84, 12], ⟨578, true, (34663/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [43, 68, 90, 27, 84, 61, 52], ⟨167, true, (113609/1000000)⟩⟩]
def state3 : List Endpoint := [⟨167, true, (113609/1000000)⟩, ⟨578, true, (34663/250000)⟩, ⟨137, false, (152803/250000)⟩, ⟨357, true, (136693/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨237, false, (24337/40000)⟩, ⟨78, false, (626307/1000000)⟩, ⟨37, false, (627687/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [43, 22, 88, 28, 84, 12, 51], ⟨169, true, (15889/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [44, 4, 88, 17, 91, 69, 55], ⟨478, true, (122007/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [9, 62, 85, 30, 92, 70, 0], ⟨468, true, (125329/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [10, 63, 86, 31, 89, 26, 4], ⟨568, true, (96399/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [12, 54, 87, 91, 94, 58, 1], ⟨478, true, (127011/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [45, 1, 87, 93, 45], ⟨56, false, (590697/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [12, 24, 88, 89, 104, 85, 84], ⟨236, true, (120619/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [45, 29, 82, 0, 103, 18, 31], ⟨16, true, (12151/125000)⟩⟩]
def state4 : List Endpoint := [⟨16, true, (12151/125000)⟩, ⟨236, true, (120619/1000000)⟩, ⟨56, false, (590697/1000000)⟩, ⟨478, true, (127011/1000000)⟩, ⟨568, true, (96399/500000)⟩, ⟨468, true, (125329/1000000)⟩, ⟨478, true, (122007/1000000)⟩, ⟨169, true, (15889/100000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨16, true, (12151/125000)⟩, ⟨236, true, (120619/1000000)⟩, ⟨56, false, (590697/1000000)⟩, ⟨478, true, (127011/1000000)⟩, ⟨568, true, (96399/500000)⟩, ⟨468, true, (125329/1000000)⟩, ⟨169, true, (15889/100000)⟩, ⟨167, true, (113609/1000000)⟩, ⟨137, false, (152803/250000)⟩, ⟨357, true, (136693/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨237, false, (24337/40000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (21567/200000)⟩, ⟨359, true, (317143/1000000)⟩, ⟨25, true, (314681/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨38, true, (243/2500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 15, 17, 18, 19, 21, 25, 31, 32, 34, 40, 41, 42, 43, 44, 45, 46, 47, 48, 51, 52, 53, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 70, 71, 75, 76, 77, 78, 80, 81, 82, 83, 84, 86, 90, 92, 94, 95, 96, 99, 102, 104, 106] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [25, 37, 45, 9, 65, 17, 64], ⟨27, true, (40891/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [25, 34, 43, 10, 16, 20, 59], ⟨17, true, (12083/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [10, 9, 46, 48, 52, 43, 42], ⟨456, true, (126971/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [26, 9, 46, 49, 50, 19], ⟨356, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [26, 41, 42, 44, 66, 65, 4], ⟨67, true, (30933/250000)⟩⟩, ⟨.polynomial 23, [4, 65, 58], ⟨25, true, (87391/250000)⟩⟩, ⟨.polynomial 24, [68, 63, 11], ⟨48, true, (311329/1000000)⟩⟩, ⟨.polynomial 25, [67, 2, 42], ⟨56, true, (77433/250000)⟩⟩]
def state5 : List Endpoint := [⟨56, true, (77433/250000)⟩, ⟨48, true, (311329/1000000)⟩, ⟨25, true, (87391/250000)⟩, ⟨67, true, (30933/250000)⟩, ⟨356, true, (34071/250000)⟩, ⟨456, true, (126971/1000000)⟩, ⟨17, true, (12083/125000)⟩, ⟨27, true, (40891/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 26, [9, 62, 4], ⟨235, true, (349903/1000000)⟩⟩, ⟨.polynomial 27, [10, 60, 53], ⟨237, true, (306619/1000000)⟩⟩, ⟨.polynomial 28, [65, 64, 7], ⟨245, true, (312971/1000000)⟩⟩, ⟨.polynomial 29, [20, 53, 44], ⟨359, true, (322693/1000000)⟩⟩, ⟨.polynomial 30, [58, 56, 19], ⟨137, true, (299609/1000000)⟩⟩, ⟨.polynomial 31, [59, 56, 19], ⟨139, true, (34489/100000)⟩⟩, ⟨.polynomial 1, [79, 33, 78, 77, 46], ⟨13, true, (108073/1000000)⟩⟩, ⟨.polynomial 2, [80, 74, 9, 35, 45], ⟨28, true, (112401/1000000)⟩⟩]
def state6 : List Endpoint := [⟨28, true, (112401/1000000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨139, true, (34489/100000)⟩, ⟨137, true, (299609/1000000)⟩, ⟨359, true, (322693/1000000)⟩, ⟨245, true, (312971/1000000)⟩, ⟨237, true, (306619/1000000)⟩, ⟨235, true, (349903/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 32, [80, 75, 0, 35, 48], ⟨18, true, (22221/200000)⟩⟩, ⟨.polynomial 3, [80, 74, 37, 9, 46], ⟨36, true, (6749/62500)⟩⟩, ⟨.polynomial 4, [83, 65, 3, 9, 48], ⟨123, true, (5839/50000)⟩⟩, ⟨.polynomial 5, [84, 37, 82, 75, 46], ⟨38, true, (97783/1000000)⟩⟩, ⟨.polynomial 33, [1, 38, 76, 67, 47], ⟨138, true, (100869/1000000)⟩⟩, ⟨.polynomial 34, [71, 0, 69, 68, 35], ⟨358, true, (26699/250000)⟩⟩, ⟨.polynomial 7, [7, 58, 80, 69, 45], ⟨15, true, (21621/200000)⟩⟩, ⟨.polynomial 9, [57, 3, 66, 82, 11, 80, 51], ⟨356, true, (139001/1000000)⟩⟩]
def state7 : List Endpoint := [⟨356, true, (139001/1000000)⟩, ⟨15, true, (21621/200000)⟩, ⟨358, true, (26699/250000)⟩, ⟨138, true, (100869/1000000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨123, true, (5839/50000)⟩, ⟨36, true, (6749/62500)⟩, ⟨18, true, (22221/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 35, [63, 25, 2, 79, 72, 78, 37], ⟨268, true, (97381/1000000)⟩⟩, ⟨.polynomial 36, [79, 11, 59, 6, 77, 71, 50], ⟨269, true, (10337/100000)⟩⟩, ⟨.polynomial 37, [3, 29, 9, 66, 85, 64, 47], ⟨47, true, (52783/500000)⟩⟩, ⟨.polynomial 13, [5, 22, 86, 71, 7, 62, 57], ⟨678, true, (99087/1000000)⟩⟩, ⟨.polynomial 15, [10, 23, 72], ⟨37, true, (81179/250000)⟩⟩, ⟨.polynomial 38, [2, 89, 69], ⟨45, true, (145783/500000)⟩⟩, ⟨.polynomial 16, [31, 84, 6], ⟨235, true, (17631/50000)⟩⟩, ⟨.polynomial 17, [85, 6, 35], ⟨258, true, (383179/1000000)⟩⟩]
def state8 : List Endpoint := [⟨258, true, (383179/1000000)⟩, ⟨235, true, (17631/50000)⟩, ⟨45, true, (145783/500000)⟩, ⟨37, true, (81179/250000)⟩, ⟨678, true, (99087/1000000)⟩, ⟨47, true, (52783/500000)⟩, ⟨269, true, (10337/100000)⟩, ⟨268, true, (97381/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 39, [66, 34], ⟨59, true, (1179/10000)⟩⟩, ⟨.polynomial 40, [23, 43], ⟨234, true, (63841/500000)⟩⟩, ⟨.polynomial 41, [0], ⟨123, true, (63841/500000)⟩⟩, ⟨.polynomial 20, [12], ⟨13, true, (21621/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [68, 89, 96, 35, 20, 65], ⟨78, false, (625073/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [69, 90, 97, 36, 100, 6], ⟨357, true, (70533/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [70, 91, 98, 37, 97, 6], ⟨578, true, (4537/31250)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [70, 88, 101, 21, 37, 26, 77], ⟨167, true, (58149/500000)⟩⟩]
def state9 : List Endpoint := [⟨167, true, (58149/500000)⟩, ⟨578, true, (4537/31250)⟩, ⟨357, true, (70533/500000)⟩, ⟨78, false, (625073/1000000)⟩, ⟨13, true, (21621/200000)⟩, ⟨123, true, (63841/500000)⟩, ⟨234, true, (63841/500000)⟩, ⟨59, true, (1179/10000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨167, true, (58149/500000)⟩, ⟨578, true, (4537/31250)⟩, ⟨357, true, (70533/500000)⟩, ⟨78, false, (625073/1000000)⟩, ⟨13, true, (21621/200000)⟩, ⟨123, true, (63841/500000)⟩, ⟨59, true, (1179/10000)⟩, ⟨45, true, (145783/500000)⟩, ⟨37, true, (81179/250000)⟩, ⟨678, true, (99087/1000000)⟩, ⟨269, true, (10337/100000)⟩, ⟨356, true, (139001/1000000)⟩, ⟨15, true, (21621/200000)⟩, ⟨358, true, (26699/250000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨36, true, (6749/62500)⟩, ⟨139, true, (34489/100000)⟩, ⟨137, true, (299609/1000000)⟩, ⟨245, true, (312971/1000000)⟩, ⟨237, true, (306619/1000000)⟩, ⟨56, true, (77433/250000)⟩, ⟨48, true, (311329/1000000)⟩, ⟨25, true, (87391/250000)⟩, ⟨67, true, (30933/250000)⟩, ⟨56, false, (590697/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨237, false, (24337/40000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 7, 10, 11, 12, 14, 16, 17, 18, 20, 22, 26, 27, 29, 30, 32, 33, 34, 35, 42, 50, 51, 52, 54, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 86, 87, 88, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [38, 11, 20, 15, 62, 16, 44], ⟨169, true, (182011/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [39, 3, 65, 9, 22, 55, 48], ⟨478, true, (64069/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [29, 53, 25, 17, 23, 56, 0], ⟨468, true, (131393/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [30, 54, 26, 18, 66, 16, 4], ⟨568, true, (200401/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [28, 47, 27, 68, 25, 51, 1], ⟨478, true, (66709/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [42, 1, 66, 25, 42], ⟨56, false, (291547/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [9, 15, 67, 29, 74, 25, 66], ⟨236, true, (62391/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [42, 18, 65, 0, 74, 11, 19], ⟨16, true, (12171/125000)⟩⟩]
def state10 : List Endpoint := [⟨16, true, (12171/125000)⟩, ⟨236, true, (62391/500000)⟩, ⟨56, false, (291547/500000)⟩, ⟨478, true, (66709/500000)⟩, ⟨568, true, (200401/1000000)⟩, ⟨468, true, (131393/1000000)⟩, ⟨478, true, (64069/500000)⟩, ⟨169, true, (182011/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [34, 59, 64, 1, 26, 63, 56], ⟨456, true, (65643/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [43, 0, 67, 68, 69, 63, 22], ⟨368, true, (94859/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [43, 55, 27, 12, 78, 32, 77], ⟨27, true, (1807/10000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [43, 52, 60, 13, 15, 23, 73], ⟨17, true, (96731/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [42, 57, 58, 60, 77, 32, 4], ⟨67, true, (32181/250000)⟩⟩, ⟨.polynomial 23, [2, 77, 70], ⟨25, true, (3667/10000)⟩⟩, ⟨.polynomial 24, [79, 75, 11], ⟨48, true, (317393/1000000)⟩⟩, ⟨.polynomial 25, [79, 2, 58], ⟨56, true, (78681/250000)⟩⟩]
def state11 : List Endpoint := [⟨56, true, (78681/250000)⟩, ⟨48, true, (317393/1000000)⟩, ⟨25, true, (3667/10000)⟩, ⟨67, true, (32181/250000)⟩, ⟨17, true, (96731/1000000)⟩, ⟨27, true, (1807/10000)⟩, ⟨368, true, (94859/1000000)⟩, ⟨456, true, (65643/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 26, [9, 74, 27], ⟨235, true, (356783/1000000)⟩⟩, ⟨.polynomial 27, [10, 73, 68], ⟨237, true, (155391/500000)⟩⟩, ⟨.polynomial 42, [11, 28, 68], ⟨239, true, (5018/15625)⟩⟩, ⟨.polynomial 28, [78, 77, 10], ⟨245, true, (158643/500000)⟩⟩, ⟨.polynomial 29, [22, 69, 61], ⟨359, true, (163533/500000)⟩⟩, ⟨.polynomial 30, [73, 72, 21], ⟨137, true, (151149/500000)⟩⟩, ⟨.polynomial 31, [74, 72, 21], ⟨139, true, (368011/1000000)⟩⟩, ⟨.polynomial 1, [91, 35, 90, 89, 63], ⟨13, true, (108109/1000000)⟩⟩]
def state12 : List Endpoint := [⟨13, true, (108109/1000000)⟩, ⟨139, true, (368011/1000000)⟩, ⟨137, true, (151149/500000)⟩, ⟨359, true, (163533/500000)⟩, ⟨245, true, (158643/500000)⟩, ⟨239, true, (5018/15625)⟩, ⟨237, true, (155391/500000)⟩, ⟨235, true, (356783/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 2, [92, 87, 10, 38, 62], ⟨28, true, (57273/500000)⟩⟩, ⟨.polynomial 32, [92, 88, 0, 37, 65], ⟨18, true, (22297/200000)⟩⟩, ⟨.polynomial 3, [92, 87, 40, 10, 63], ⟨36, true, (108747/1000000)⟩⟩, ⟨.polynomial 5, [95, 40, 93, 87, 62], ⟨38, true, (12363/125000)⟩⟩, ⟨.polynomial 33, [33, 41, 88, 81, 63], ⟨138, true, (103823/1000000)⟩⟩, ⟨.polynomial 34, [84, 0, 83, 82, 57], ⟨358, true, (53651/500000)⟩⟩, ⟨.polynomial 7, [6, 74, 92, 83, 61], ⟨15, true, (10811/100000)⟩⟩, ⟨.polynomial 43, [13, 37, 80, 17, 12, 95, 69], ⟨279, true, (28697/250000)⟩⟩]
def state13 : List Endpoint := [⟨279, true, (28697/250000)⟩, ⟨15, true, (10811/100000)⟩, ⟨358, true, (53651/500000)⟩, ⟨138, true, (103823/1000000)⟩, ⟨38, true, (12363/125000)⟩, ⟨36, true, (108747/1000000)⟩, ⟨18, true, (22297/200000)⟩, ⟨28, true, (57273/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨279, true, (28697/250000)⟩, ⟨15, true, (10811/100000)⟩, ⟨358, true, (53651/500000)⟩, ⟨38, true, (12363/125000)⟩, ⟨36, true, (108747/1000000)⟩, ⟨18, true, (22297/200000)⟩, ⟨28, true, (57273/500000)⟩, ⟨139, true, (368011/1000000)⟩, ⟨137, true, (151149/500000)⟩, ⟨359, true, (163533/500000)⟩, ⟨245, true, (158643/500000)⟩, ⟨237, true, (155391/500000)⟩, ⟨235, true, (356783/1000000)⟩, ⟨56, true, (78681/250000)⟩, ⟨48, true, (317393/1000000)⟩, ⟨25, true, (3667/10000)⟩, ⟨67, true, (32181/250000)⟩, ⟨17, true, (96731/1000000)⟩, ⟨27, true, (1807/10000)⟩, ⟨368, true, (94859/1000000)⟩, ⟨236, true, (62391/500000)⟩, ⟨56, false, (291547/500000)⟩, ⟨478, true, (66709/500000)⟩, ⟨568, true, (200401/1000000)⟩, ⟨45, true, (145783/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨237, false, (24337/40000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 39, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 9, [41, 3, 49, 62, 9, 60, 35], ⟨356, true, (69911/500000)⟩⟩, ⟨.polynomial 44, [25, 20, 47, 5, 15, 0, 37], ⟨346, true, (3749/40000)⟩⟩, ⟨.polynomial 37, [3, 24, 7, 49, 64, 47, 31], ⟨47, true, (53217/500000)⟩⟩, ⟨.polynomial 13, [5, 19, 65, 53, 6, 45, 40], ⟨678, true, (99889/1000000)⟩⟩, ⟨.polynomial 45, [71, 27, 16, 64, 19, 23, 41], ⟨268, true, (49403/500000)⟩⟩, ⟨.polynomial 38, [2, 68, 52], ⟨45, true, (146217/500000)⟩⟩, ⟨.polynomial 16, [26, 63, 5], ⟨235, true, (89401/250000)⟩⟩, ⟨.polynomial 17, [64, 2, 30], ⟨258, true, (392207/1000000)⟩⟩]
def state14 : List Endpoint := [⟨258, true, (392207/1000000)⟩, ⟨235, true, (89401/250000)⟩, ⟨45, true, (146217/500000)⟩, ⟨268, true, (49403/500000)⟩, ⟨678, true, (99889/1000000)⟩, ⟨47, true, (53217/500000)⟩, ⟨346, true, (3749/40000)⟩, ⟨356, true, (69911/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 46, [64, 8, 48], ⟨259, true, (75197/250000)⟩⟩, ⟨.polynomial 40, [20, 34], ⟨234, true, (16177/125000)⟩⟩, ⟨.polynomial 41, [0], ⟨123, true, (16177/125000)⟩⟩, ⟨.polynomial 20, [12], ⟨13, true, (10811/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [51, 68, 75, 30, 18, 48], ⟨78, false, (624783/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [52, 69, 76, 31, 78, 6], ⟨357, true, (141737/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [53, 70, 77, 32, 76, 6], ⟨578, true, (146401/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [53, 13, 79, 19, 32, 23, 60], ⟨167, true, (116607/1000000)⟩⟩]
def state15 : List Endpoint := [⟨167, true, (116607/1000000)⟩, ⟨578, true, (146401/1000000)⟩, ⟨357, true, (141737/1000000)⟩, ⟨78, false, (624783/1000000)⟩, ⟨13, true, (10811/100000)⟩, ⟨123, true, (16177/125000)⟩, ⟨234, true, (16177/125000)⟩, ⟨259, true, (75197/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [53, 15, 29, 20, 77, 23, 59], ⟨169, true, (47937/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [44, 67, 33, 21, 31, 70, 39], ⟨468, true, (133249/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [45, 68, 34, 22, 80, 20, 3], ⟨568, true, (100501/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [40, 61, 35, 82, 33, 65, 1], ⟨478, true, (16901/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [56, 1, 80, 33, 56], ⟨56, false, (582493/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [8, 17, 81, 37, 88, 32, 80], ⟨236, true, (125417/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [56, 21, 79, 0, 88, 10, 23], ⟨16, true, (48691/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [49, 73, 78, 1, 33, 77, 70], ⟨456, true, (26389/200000)⟩⟩]
def state16 : List Endpoint := [⟨456, true, (26389/200000)⟩, ⟨16, true, (48691/500000)⟩, ⟨236, true, (125417/1000000)⟩, ⟨56, false, (582493/1000000)⟩, ⟨478, true, (16901/125000)⟩, ⟨568, true, (100501/500000)⟩, ⟨468, true, (133249/1000000)⟩, ⟨169, true, (47937/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [57, 0, 81, 82, 83, 77, 26], ⟨368, true, (94927/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [57, 69, 33, 11, 92, 40, 91], ⟨27, true, (187397/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [57, 66, 74, 12, 14, 27, 87], ⟨17, true, (24183/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [57, 71, 72, 74, 91, 40, 4], ⟨67, true, (129533/1000000)⟩⟩, ⟨.polynomial 23, [2, 91, 84], ⟨25, true, (373397/1000000)⟩⟩, ⟨.polynomial 24, [93, 89, 11], ⟨48, true, (319249/1000000)⟩⟩, ⟨.polynomial 25, [93, 2, 72], ⟨56, true, (315533/1000000)⟩⟩, ⟨.polynomial 26, [9, 88, 30], ⟨235, true, (358239/1000000)⟩⟩]
def state17 : List Endpoint := [⟨235, true, (358239/1000000)⟩, ⟨56, true, (315533/1000000)⟩, ⟨48, true, (319249/1000000)⟩, ⟨25, true, (373397/1000000)⟩, ⟨67, true, (129533/1000000)⟩, ⟨17, true, (24183/250000)⟩, ⟨27, true, (187397/1000000)⟩, ⟨368, true, (94927/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨235, true, (358239/1000000)⟩, ⟨56, true, (315533/1000000)⟩, ⟨48, true, (319249/1000000)⟩, ⟨25, true, (373397/1000000)⟩, ⟨67, true, (129533/1000000)⟩, ⟨17, true, (24183/250000)⟩, ⟨27, true, (187397/1000000)⟩, ⟨368, true, (94927/1000000)⟩, ⟨456, true, (26389/200000)⟩, ⟨236, true, (125417/1000000)⟩, ⟨56, false, (582493/1000000)⟩, ⟨478, true, (16901/125000)⟩, ⟨568, true, (100501/500000)⟩, ⟨169, true, (47937/250000)⟩, ⟨167, true, (116607/1000000)⟩, ⟨357, true, (141737/1000000)⟩, ⟨13, true, (10811/100000)⟩, ⟨123, true, (16177/125000)⟩, ⟨259, true, (75197/250000)⟩, ⟨45, true, (146217/500000)⟩, ⟨15, true, (10811/100000)⟩, ⟨358, true, (53651/500000)⟩, ⟨38, true, (12363/125000)⟩, ⟨247, false, (597/1000)⟩, ⟨237, false, (24337/40000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 18, 20, 21, 23, 26, 33, 34, 35, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 27, [9, 52, 47], ⟨237, true, (311417/1000000)⟩⟩, ⟨.polynomial 28, [56, 55, 9], ⟨245, true, (63589/200000)⟩⟩, ⟨.polynomial 29, [17, 47, 39], ⟨359, true, (327737/1000000)⟩⟩, ⟨.polynomial 30, [51, 50, 17], ⟨137, true, (302607/1000000)⟩⟩, ⟨.polynomial 31, [52, 50, 17], ⟨139, true, (94437/250000)⟩⟩, ⟨.polynomial 2, [69, 64, 8, 27, 39], ⟨28, true, (11577/100000)⟩⟩, ⟨.polynomial 32, [69, 65, 0, 26, 42], ⟨18, true, (55839/500000)⟩⟩, ⟨.polynomial 3, [69, 64, 29, 8, 40], ⟨36, true, (109241/1000000)⟩⟩]
def state18 : List Endpoint := [⟨36, true, (109241/1000000)⟩, ⟨18, true, (55839/500000)⟩, ⟨28, true, (11577/100000)⟩, ⟨139, true, (94437/250000)⟩, ⟨137, true, (302607/1000000)⟩, ⟨359, true, (327737/1000000)⟩, ⟨245, true, (63589/200000)⟩, ⟨237, true, (311417/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 5, [72, 29, 70, 64, 39], ⟨38, true, (98967/1000000)⟩⟩, ⟨.polynomial 33, [26, 30, 65, 58, 40], ⟨138, true, (26039/250000)⟩⟩, ⟨.polynomial 34, [61, 0, 60, 59, 36], ⟨358, true, (107359/1000000)⟩⟩, ⟨.polynomial 9, [49, 2, 57, 70, 8, 68, 43], ⟨356, true, (139913/1000000)⟩⟩, ⟨.polynomial 36, [66, 7, 50, 29, 30, 60, 41], ⟨269, true, (11319/100000)⟩⟩, ⟨.polynomial 44, [32, 20, 56, 5, 15, 1, 46], ⟨346, true, (94223/1000000)⟩⟩, ⟨.polynomial 37, [34, 25, 7, 58, 73, 56, 41], ⟨47, true, (53343/500000)⟩⟩, ⟨.polynomial 13, [4, 19, 74, 62, 6, 54, 49], ⟨678, true, (100003/1000000)⟩⟩]
def state19 : List Endpoint := [⟨678, true, (100003/1000000)⟩, ⟨47, true, (53343/500000)⟩, ⟨346, true, (94223/1000000)⟩, ⟨269, true, (11319/100000)⟩, ⟨356, true, (139913/1000000)⟩, ⟨358, true, (107359/1000000)⟩, ⟨138, true, (26039/250000)⟩, ⟨38, true, (98967/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 45, [80, 28, 16, 73, 19, 23, 50], ⟨268, true, (49889/500000)⟩⟩, ⟨.polynomial 38, [2, 77, 61], ⟨45, true, (146343/500000)⟩⟩, ⟨.polynomial 16, [27, 72, 6], ⟨235, true, (35833/100000)⟩⟩, ⟨.polynomial 17, [73, 2, 31], ⟨258, true, (19689/50000)⟩⟩, ⟨.polynomial 39, [58, 30], ⟨59, true, (60069/500000)⟩⟩, ⟨.polynomial 40, [20, 44], ⟨234, true, (1621/12500)⟩⟩, ⟨.polynomial 41, [0], ⟨123, true, (1621/12500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [59, 76, 83, 29, 17, 56], ⟨78, false, (312309/500000)⟩⟩]
def state20 : List Endpoint := [⟨78, false, (312309/500000)⟩, ⟨123, true, (1621/12500)⟩, ⟨234, true, (1621/12500)⟩, ⟨59, true, (60069/500000)⟩, ⟨258, true, (19689/50000)⟩, ⟨235, true, (35833/100000)⟩, ⟨45, true, (146343/500000)⟩, ⟨268, true, (49889/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [60, 77, 84, 30, 86, 5], ⟨357, true, (28367/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [61, 78, 85, 31, 84, 5], ⟨578, true, (146613/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [61, 12, 87, 18, 31, 22, 68], ⟨167, true, (116643/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [61, 15, 28, 19, 85, 22, 67], ⟨169, true, (195507/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [53, 75, 32, 20, 30, 78, 39], ⟨468, true, (133867/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [54, 76, 33, 21, 88, 18, 3], ⟨568, true, (201109/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [40, 69, 34, 90, 32, 73, 1], ⟨478, true, (135647/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [7, 15, 88, 35, 95, 30, 87], ⟨236, true, (1569/12500)⟩⟩]
def state21 : List Endpoint := [⟨236, true, (1569/12500)⟩, ⟨478, true, (135647/1000000)⟩, ⟨568, true, (201109/1000000)⟩, ⟨468, true, (133867/1000000)⟩, ⟨169, true, (195507/1000000)⟩, ⟨167, true, (116643/1000000)⟩, ⟨578, true, (146613/1000000)⟩, ⟨357, true, (28367/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨236, true, (1569/12500)⟩, ⟨478, true, (135647/1000000)⟩, ⟨568, true, (201109/1000000)⟩, ⟨468, true, (133867/1000000)⟩, ⟨169, true, (195507/1000000)⟩, ⟨167, true, (116643/1000000)⟩, ⟨357, true, (28367/200000)⟩, ⟨123, true, (1621/12500)⟩, ⟨59, true, (60069/500000)⟩, ⟨45, true, (146343/500000)⟩, ⟨269, true, (11319/100000)⟩, ⟨356, true, (139913/1000000)⟩, ⟨358, true, (107359/1000000)⟩, ⟨38, true, (98967/1000000)⟩, ⟨137, true, (302607/1000000)⟩, ⟨245, true, (63589/200000)⟩, ⟨56, true, (315533/1000000)⟩, ⟨25, true, (373397/1000000)⟩, ⟨17, true, (24183/250000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨237, false, (24337/40000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 7, 9, 11, 14, 19, 20, 21, 23, 28, 30, 33, 35, 37, 48, 52, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [29, 11, 52, 0, 61, 19, 20], ⟨16, true, (12173/125000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [23, 46, 51, 1, 16, 50, 43], ⟨456, true, (66023/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [30, 0, 54, 55, 56, 50, 14], ⟨368, true, (18987/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [30, 42, 17, 9, 65, 20, 64], ⟨27, true, (94903/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [30, 43, 44, 46, 63, 20, 3], ⟨67, true, (2026/15625)⟩⟩, ⟨.polynomial 23, [1, 63, 56], ⟨25, true, (187903/500000)⟩⟩, ⟨.polynomial 24, [65, 61, 9], ⟨48, true, (319867/1000000)⟩⟩, ⟨.polynomial 25, [65, 2, 44], ⟨56, true, (19729/62500)⟩⟩]
def state22 : List Endpoint := [⟨56, true, (19729/62500)⟩, ⟨48, true, (319867/1000000)⟩, ⟨25, true, (187903/500000)⟩, ⟨67, true, (2026/15625)⟩, ⟨27, true, (94903/500000)⟩, ⟨368, true, (18987/200000)⟩, ⟨456, true, (66023/500000)⟩, ⟨16, true, (12173/125000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 26, [8, 60, 19], ⟨235, true, (358433/1000000)⟩⟩, ⟨.polynomial 27, [9, 59, 54], ⟨237, true, (1947/6250)⟩⟩, ⟨.polynomial 42, [10, 20, 54], ⟨239, true, (33171/100000)⟩⟩, ⟨.polynomial 28, [64, 63, 9], ⟨245, true, (159023/500000)⟩⟩, ⟨.polynomial 29, [18, 55, 47], ⟨359, true, (65567/200000)⟩⟩, ⟨.polynomial 30, [59, 58, 18], ⟨137, true, (302643/1000000)⟩⟩, ⟨.polynomial 31, [60, 58, 18], ⟨139, true, (381507/1000000)⟩⟩, ⟨.polynomial 2, [77, 72, 9, 28, 47], ⟨28, true, (116069/1000000)⟩⟩]
def state23 : List Endpoint := [⟨28, true, (116069/1000000)⟩, ⟨139, true, (381507/1000000)⟩, ⟨137, true, (302643/1000000)⟩, ⟨359, true, (65567/200000)⟩, ⟨245, true, (159023/500000)⟩, ⟨239, true, (33171/100000)⟩, ⟨237, true, (1947/6250)⟩, ⟨235, true, (358433/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 32, [77, 73, 0, 36, 50], ⟨18, true, (27931/250000)⟩⟩, ⟨.polynomial 3, [77, 72, 30, 9, 48], ⟨36, true, (54639/500000)⟩⟩, ⟨.polynomial 5, [80, 30, 78, 72, 47], ⟨38, true, (49487/500000)⟩⟩, ⟨.polynomial 33, [26, 31, 73, 66, 48], ⟨138, true, (104203/1000000)⟩⟩, ⟨.polynomial 34, [69, 0, 68, 67, 44], ⟨358, true, (107367/1000000)⟩⟩, ⟨.polynomial 43, [11, 29, 64, 15, 10, 79, 53], ⟨279, true, (117769/1000000)⟩⟩, ⟨.polynomial 9, [58, 3, 66, 79, 9, 77, 52], ⟨356, true, (69963/500000)⟩⟩, ⟨.polynomial 44, [32, 20, 64, 5, 16, 0, 54], ⟨346, true, (2359/25000)⟩⟩]
def state24 : List Endpoint := [⟨346, true, (2359/25000)⟩, ⟨356, true, (69963/500000)⟩, ⟨279, true, (117769/1000000)⟩, ⟨358, true, (107367/1000000)⟩, ⟨138, true, (104203/1000000)⟩, ⟨38, true, (49487/500000)⟩, ⟨36, true, (54639/500000)⟩, ⟨18, true, (27931/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 37, [44, 25, 7, 66, 81, 64, 49], ⟨47, true, (26687/250000)⟩⟩, ⟨.polynomial 13, [4, 20, 82, 70, 6, 62, 57], ⟨678, true, (100021/1000000)⟩⟩, ⟨.polynomial 45, [88, 28, 17, 81, 20, 23, 58], ⟨268, true, (50037/500000)⟩⟩, ⟨.polynomial 38, [2, 85, 69], ⟨45, true, (73187/250000)⟩⟩, ⟨.polynomial 16, [28, 80, 5], ⟨235, true, (179223/500000)⟩⟩, ⟨.polynomial 17, [81, 2, 31], ⟨258, true, (394183/1000000)⟩⟩, ⟨.polynomial 46, [81, 8, 65], ⟨259, true, (303769/1000000)⟩⟩, ⟨.polynomial 40, [21, 52], ⟨234, true, (129723/1000000)⟩⟩]
def state25 : List Endpoint := [⟨234, true, (129723/1000000)⟩, ⟨259, true, (303769/1000000)⟩, ⟨258, true, (394183/1000000)⟩, ⟨235, true, (179223/500000)⟩, ⟨45, true, (73187/250000)⟩, ⟨268, true, (50037/500000)⟩, ⟨678, true, (100021/1000000)⟩, ⟨47, true, (26687/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 41, [0], ⟨123, true, (129723/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [67, 84, 91, 29, 17, 64], ⟨78, false, (312289/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [68, 85, 92, 30, 94, 5], ⟨357, true, (141851/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [69, 86, 93, 31, 92, 5], ⟨578, true, (36667/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [69, 12, 95, 18, 54, 22, 76], ⟨167, true, (14581/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [69, 14, 29, 19, 93, 22, 75], ⟨169, true, (24613/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [61, 83, 33, 20, 31, 86, 39], ⟨468, true, (134037/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [62, 84, 34, 21, 96, 18, 3], ⟨568, true, (100563/500000)⟩⟩]
def state26 : List Endpoint := [⟨568, true, (100563/500000)⟩, ⟨468, true, (134037/1000000)⟩, ⟨169, true, (24613/125000)⟩, ⟨167, true, (14581/125000)⟩, ⟨578, true, (36667/250000)⟩, ⟨357, true, (141851/1000000)⟩, ⟨78, false, (312289/500000)⟩, ⟨123, true, (129723/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨568, true, (100563/500000)⟩, ⟨468, true, (134037/1000000)⟩, ⟨169, true, (24613/125000)⟩, ⟨167, true, (14581/125000)⟩, ⟨357, true, (141851/1000000)⟩, ⟨78, false, (312289/500000)⟩, ⟨123, true, (129723/1000000)⟩, ⟨259, true, (303769/1000000)⟩, ⟨45, true, (73187/250000)⟩, ⟨678, true, (100021/1000000)⟩, ⟨356, true, (69963/500000)⟩, ⟨358, true, (107367/1000000)⟩, ⟨38, true, (49487/500000)⟩, ⟨137, true, (302643/1000000)⟩, ⟨245, true, (159023/500000)⟩, ⟨237, true, (1947/6250)⟩, ⟨56, true, (19729/62500)⟩, ⟨25, true, (187903/500000)⟩, ⟨67, true, (2026/15625)⟩, ⟨17, true, (24183/250000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨237, false, (24337/40000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 5, 6, 7, 9, 12, 14, 17, 19, 21, 26, 28, 30, 32, 34, 35, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [31, 0, 55, 16, 31], ⟨56, false, (582369/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [6, 10, 56, 19, 63, 16, 55], ⟨236, true, (125537/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [31, 12, 54, 0, 63, 22, 23], ⟨16, true, (19477/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [26, 48, 53, 1, 17, 52, 45], ⟨456, true, (66031/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [32, 0, 56, 57, 58, 52, 15], ⟨368, true, (11867/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [32, 44, 18, 9, 67, 22, 66], ⟨27, true, (190649/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [32, 45, 46, 48, 65, 22, 3], ⟨67, true, (25937/200000)⟩⟩, ⟨.polynomial 23, [1, 65, 58], ⟨25, true, (376649/1000000)⟩⟩]
def state27 : List Endpoint := [⟨25, true, (376649/1000000)⟩, ⟨67, true, (25937/200000)⟩, ⟨27, true, (190649/1000000)⟩, ⟨368, true, (11867/125000)⟩, ⟨456, true, (66031/500000)⟩, ⟨16, true, (19477/200000)⟩, ⟨236, true, (125537/1000000)⟩, ⟨56, false, (582369/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 24, [67, 63, 9], ⟨48, true, (320037/1000000)⟩⟩, ⟨.polynomial 25, [67, 2, 46], ⟨56, true, (63137/200000)⟩⟩, ⟨.polynomial 26, [8, 62, 20], ⟨235, true, (358463/1000000)⟩⟩, ⟨.polynomial 27, [9, 61, 56], ⟨237, true, (311537/1000000)⟩⟩, ⟨.polynomial 29, [16, 55, 47], ⟨359, true, (327851/1000000)⟩⟩, ⟨.polynomial 30, [59, 58, 16], ⟨137, true, (37831/125000)⟩⟩, ⟨.polynomial 31, [60, 58, 16], ⟨139, true, (47863/125000)⟩⟩, ⟨.polynomial 2, [77, 72, 7, 27, 47], ⟨28, true, (116167/1000000)⟩⟩]
def state28 : List Endpoint := [⟨28, true, (116167/1000000)⟩, ⟨139, true, (47863/125000)⟩, ⟨137, true, (37831/125000)⟩, ⟨359, true, (327851/1000000)⟩, ⟨237, true, (311537/1000000)⟩, ⟨235, true, (358463/1000000)⟩, ⟨56, true, (63137/200000)⟩, ⟨48, true, (320037/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 3, [76, 71, 28, 6, 47], ⟨36, true, (109283/1000000)⟩⟩, ⟨.polynomial 5, [79, 28, 77, 71, 46], ⟨38, true, (3959/40000)⟩⟩, ⟨.polynomial 33, [24, 29, 72, 65, 47], ⟨138, true, (104211/1000000)⟩⟩, ⟨.polynomial 34, [68, 0, 67, 66, 44], ⟨358, true, (13421/125000)⟩⟩, ⟨.polynomial 6, [80, 71, 78, 9, 54], ⟨357, true, (141853/1000000)⟩⟩, ⟨.polynomial 9, [57, 3, 65, 78, 8, 76, 51], ⟨356, true, (17491/125000)⟩⟩, ⟨.polynomial 36, [74, 7, 58, 28, 29, 68, 49], ⟨269, true, (114151/1000000)⟩⟩, ⟨.polynomial 44, [31, 18, 64, 6, 14, 1, 54], ⟨346, true, (23599/250000)⟩⟩]
def state29 : List Endpoint := [⟨346, true, (23599/250000)⟩, ⟨269, true, (114151/1000000)⟩, ⟨356, true, (17491/125000)⟩, ⟨357, true, (141853/1000000)⟩, ⟨358, true, (13421/125000)⟩, ⟨138, true, (104211/1000000)⟩, ⟨38, true, (3959/40000)⟩, ⟨36, true, (109283/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨346, true, (23599/250000)⟩, ⟨269, true, (114151/1000000)⟩, ⟨356, true, (17491/125000)⟩, ⟨357, true, (141853/1000000)⟩, ⟨358, true, (13421/125000)⟩, ⟨38, true, (3959/40000)⟩, ⟨36, true, (109283/1000000)⟩, ⟨28, true, (116167/1000000)⟩, ⟨139, true, (47863/125000)⟩, ⟨137, true, (37831/125000)⟩, ⟨237, true, (311537/1000000)⟩, ⟨235, true, (358463/1000000)⟩, ⟨56, true, (63137/200000)⟩, ⟨25, true, (376649/1000000)⟩, ⟨67, true, (25937/200000)⟩, ⟨27, true, (190649/1000000)⟩, ⟨368, true, (11867/125000)⟩, ⟨16, true, (19477/200000)⟩, ⟨56, false, (582369/1000000)⟩, ⟨568, true, (100563/500000)⟩, ⟨17, true, (24183/250000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 21, 23, 24, 43, 44, 45, 46, 48, 50, 51, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 13, [4, 14, 48, 40, 5, 33, 28], ⟨678, true, (12503/125000)⟩⟩, ⟨.polynomial 45, [54, 20, 12, 47, 14, 17, 29], ⟨268, true, (100171/1000000)⟩⟩, ⟨.polynomial 17, [46, 0, 21], ⟨258, true, (394297/1000000)⟩⟩, ⟨.polynomial 39, [35, 21], ⟨59, true, (30043/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [34, 47, 53, 19, 11, 31], ⟨78, false, (124913/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [35, 48, 54, 20, 53, 2], ⟨578, true, (146683/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [35, 6, 56, 12, 26, 15, 42], ⟨167, true, (116649/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [35, 9, 19, 13, 54, 15, 41], ⟨169, true, (98707/500000)⟩⟩]
def state30 : List Endpoint := [⟨169, true, (98707/500000)⟩, ⟨167, true, (116649/1000000)⟩, ⟨578, true, (146683/1000000)⟩, ⟨78, false, (124913/200000)⟩, ⟨59, true, (30043/250000)⟩, ⟨258, true, (394297/1000000)⟩, ⟨268, true, (100171/1000000)⟩, ⟨678, true, (12503/125000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [32, 48, 22, 14, 56, 12, 2], ⟨568, true, (20113/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [36, 0, 55, 21, 60, 14], ⟨36, true, (27321/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [37, 1, 56, 22, 37], ⟨56, false, (116473/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [6, 10, 57, 25, 64, 21, 56], ⟨236, true, (6277/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [38, 47, 21, 15, 65, 25, 64], ⟨27, true, (95471/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [38, 48, 49, 50, 63, 25, 30], ⟨67, true, (16211/125000)⟩⟩, ⟨.polynomial 23, [1, 63, 57], ⟨25, true, (188471/500000)⟩⟩, ⟨.polynomial 25, [64, 1, 48], ⟨56, true, (39461/125000)⟩⟩]
def state31 : List Endpoint := [⟨56, true, (39461/125000)⟩, ⟨25, true, (188471/500000)⟩, ⟨67, true, (16211/125000)⟩, ⟨27, true, (95471/500000)⟩, ⟨236, true, (6277/50000)⟩, ⟨56, false, (116473/200000)⟩, ⟨36, true, (27321/250000)⟩, ⟨568, true, (20113/100000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 26, [4, 60, 18], ⟨235, true, (89617/250000)⟩⟩, ⟨.polynomial 27, [5, 59, 57], ⟨237, true, (15577/50000)⟩⟩, ⟨.polynomial 42, [6, 19, 57], ⟨239, true, (332691/1000000)⟩⟩, ⟨.polynomial 30, [60, 59, 12], ⟨137, true, (302649/1000000)⟩⟩, ⟨.polynomial 31, [61, 59, 12], ⟨139, true, (191707/500000)⟩⟩, ⟨.polynomial 2, [74, 69, 6, 26, 49], ⟨28, true, (116201/1000000)⟩⟩, ⟨.polynomial 6, [73, 65, 71, 5, 52], ⟨357, true, (70927/500000)⟩⟩, ⟨.polynomial 43, [5, 19, 61, 8, 4, 72, 51], ⟨279, true, (118009/1000000)⟩⟩]
def state32 : List Endpoint := [⟨279, true, (118009/1000000)⟩, ⟨357, true, (70927/500000)⟩, ⟨28, true, (116201/1000000)⟩, ⟨139, true, (191707/500000)⟩, ⟨137, true, (302649/1000000)⟩, ⟨239, true, (332691/1000000)⟩, ⟨237, true, (15577/50000)⟩, ⟨235, true, (89617/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨279, true, (118009/1000000)⟩, ⟨357, true, (70927/500000)⟩, ⟨28, true, (116201/1000000)⟩, ⟨139, true, (191707/500000)⟩, ⟨137, true, (302649/1000000)⟩, ⟨237, true, (15577/50000)⟩, ⟨56, true, (39461/125000)⟩, ⟨25, true, (188471/500000)⟩, ⟨67, true, (16211/125000)⟩, ⟨27, true, (95471/500000)⟩, ⟨56, false, (116473/200000)⟩, ⟨36, true, (27321/250000)⟩, ⟨678, true, (12503/125000)⟩, ⟨356, true, (17491/125000)⟩, ⟨16, true, (19477/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 13, 14, 23, 26, 41, 45, 46, 47, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 46, [35, 0, 23], ⟨259, true, (304009/1000000)⟩⟩, ⟨.polynomial 39, [25, 11], ⟨59, true, (120173/1000000)⟩⟩, ⟨.polynomial 40, [7, 19], ⟨234, true, (32433/250000)⟩⟩, ⟨.polynomial 41, [0], ⟨123, true, (32433/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [26, 39, 44, 13, 6, 24], ⟨78, false, (7807/12500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [26, 18, 11, 16, 44, 8, 31], ⟨169, true, (98799/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [1, 18, 44, 14, 50, 11, 43], ⟨236, true, (125541/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [26, 34, 11, 8, 51, 14, 50], ⟨27, true, (191043/1000000)⟩⟩]
def state33 : List Endpoint := [⟨27, true, (191043/1000000)⟩, ⟨236, true, (125541/1000000)⟩, ⟨169, true, (98799/500000)⟩, ⟨78, false, (7807/12500)⟩, ⟨123, true, (32433/250000)⟩, ⟨234, true, (32433/250000)⟩, ⟨59, true, (120173/1000000)⟩, ⟨259, true, (304009/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [26, 35, 36, 37, 49, 14, 22], ⟨67, true, (129689/1000000)⟩⟩, ⟨.polynomial 23, [1, 49, 44], ⟨25, true, (377043/1000000)⟩⟩, ⟨.polynomial 47, [21, 1, 42], ⟨37, true, (331973/1000000)⟩⟩, ⟨.polynomial 25, [51, 2, 36], ⟨56, true, (315689/1000000)⟩⟩, ⟨.polynomial 26, [5, 48, 25], ⟨235, true, (358469/1000000)⟩⟩, ⟨.polynomial 27, [6, 47, 45], ⟨237, true, (311541/1000000)⟩⟩, ⟨.polynomial 31, [47, 45, 8], ⟨139, true, (191799/500000)⟩⟩, ⟨.polynomial 36, [51, 0, 39, 11, 14, 48, 34], ⟨269, true, (114253/1000000)⟩⟩]
def state34 : List Endpoint := [⟨269, true, (114253/1000000)⟩, ⟨139, true, (191799/500000)⟩, ⟨237, true, (311541/1000000)⟩, ⟨235, true, (358469/1000000)⟩, ⟨56, true, (315689/1000000)⟩, ⟨37, true, (331973/1000000)⟩, ⟨25, true, (377043/1000000)⟩, ⟨67, true, (129689/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 48, [9, 0, 47], ⟨239, true, (166397/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [38, 30, 5, 28, 56, 2, 43], ⟨169, true, (39533/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [37, 45, 22, 19, 62, 8, 61], ⟨27, true, (95539/500000)⟩⟩, ⟨.polynomial 23, [0, 59, 54], ⟨25, true, (188539/500000)⟩⟩, ⟨.polynomial 31, [53, 51, 2], ⟨139, true, (76733/200000)⟩⟩, ⟨.polynomial 43, [7, 19, 51, 1, 4, 61, 42], ⟨279, true, (59017/500000)⟩⟩, ⟨.polynomial 46, [57, 0, 45], ⟨259, true, (152017/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [44, 36, 11, 34, 62, 2, 49], ⟨169, true, (197689/1000000)⟩⟩]
def state35 : List Endpoint := [⟨169, true, (197689/1000000)⟩, ⟨259, true, (152017/500000)⟩, ⟨279, true, (59017/500000)⟩, ⟨139, true, (76733/200000)⟩, ⟨25, true, (188539/500000)⟩, ⟨27, true, (95539/500000)⟩, ⟨169, true, (39533/200000)⟩, ⟨239, true, (166397/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨169, true, (197689/1000000)⟩, ⟨259, true, (152017/500000)⟩, ⟨139, true, (76733/200000)⟩, ⟨235, true, (358469/1000000)⟩, ⟨37, true, (331973/1000000)⟩, ⟨123, true, (32433/250000)⟩, ⟨357, true, (70927/500000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨135, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩]
theorem retainChecked36 : references state35 [0, 1, 3, 11, 13, 20, 25, 39, 40, 43, 45, 47, 48, 49, 50, 54, 55, 57, 60, 63, 64, 66] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [10, 6, 20, 4, 19, 2, 14], ⟨179, true, (387/3125)⟩⟩, ⟨.polynomial 31, [18, 17, 1], ⟨139, true, (383689/1000000)⟩⟩, ⟨.polynomial 36, [20, 0, 14, 7, 3, 19, 11], ⟨269, true, (57133/500000)⟩⟩, ⟨.polynomial 49, [24, 2, 11, 18, 10, 14, 12], ⟨79, true, (120997/1000000)⟩⟩]
def state36 : List Endpoint := [⟨79, true, (120997/1000000)⟩, ⟨269, true, (57133/500000)⟩, ⟨139, true, (383689/1000000)⟩, ⟨179, true, (387/3125)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[1]), ((-358469/1000000),[])]
def factor1 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-70927/500000),[])]
def factor2 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-57133/500000),[])]
def factor3 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-120997/1000000),[])]
def factor6 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state36, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨235, true, (358469/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((358469/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (70927/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((70927/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (57133/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((57133/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (120997/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((120997/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(31657/55000)), ((31/251),(259013/500000)), ((240987/500000),(220/251)), ((23343/55000),(220/251)), ((446507/1000000),(220/251)), ((23343/55000),(220/251)), ((286437/1000000),(353199/500000)), ((43301/200000),(629477/1000000)), ((12097/62500),(730983/1000000)), ((258709/500000),(220/251)), ((10962/15625),1), ((31/251),(532221/1000000)), ((31/251),(260199/500000)), ((611627/1000000),1)]

def cutGroup0 : List Cut := [⟨0,1,false,(259013/500000)⟩, ⟨0,2,true,(240987/500000)⟩, ⟨1,8,false,(734641/1000000)⟩, ⟨2,6,true,(237771/1000000)⟩, ⟨3,6,true,(286437/1000000)⟩, ⟨4,6,false,(353199/500000)⟩, ⟨5,8,true,(12097/62500)⟩, ⟨6,8,false,(730983/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmmm.Stage1.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state36, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS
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
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  exact coordinate_bounds p hbox hs hstate36


end Stage0

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : Stage0.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR
  exact Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmmmpmm
