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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRppmmm

/-! The scalar contradiction of the BC/FS route BoundsRppmmmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRppmmmppm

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

def facts : List SFact := [Bracket.fact (1,8,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,2,1) false, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (4,6,9) false, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((342583278581/6902500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((4606319700791/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((8181201766673/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((142564611/196093750000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (4,6,9) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  let tb12 := (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: tb4
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩]) ht4 (by rfl)
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (5,6,2) false) :: tb12
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht12 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (1,8,7) true) := by
    have hp : InTriangle (W 6) (W 8) (W 1) (W 3) := ⟨Bracket.read_sound (b := (8,1,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (1,3,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (3,8,6)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 8) (W 1) (W 3) := by
      intro hq
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (1,8,7) true
    change 0 < sarea (W 1) (W 8) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (1,8,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨149, false, (23253/50000)⟩, ⟨138, false, (69/100)⟩, ⟨137, false, (1534490538149/2510000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26011782507/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26747/50000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (549118407/3150050000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (23253/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((23253/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,7) false (1534490538149/2510000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((1534490538149/2510000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (26011782507/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((26011782507/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (411891945741/627500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((411891945741/627500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (26747/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-26747/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (549118407/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-549118407/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(-1,[345, 137]), (-1,[134, 357]), (1,[347, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (1,[346, 137]), (-1,[347, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (-1,[367, 145]), (1,[357, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨3,2,1,6,7⟩
def clause : Clause := [[(-1,[123, 367]), (1,[236, 137]), (-1,[237, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (-1,[14, 137]), (1,[17, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 7 9 2 4 1 6
def clause : Clause := [[(-1,[124, 679]), (1,[146, 279]), (-1,[126, 479]), (-1,[246, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (-1,[469, 123]), (1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    signed_clause hs C22.terms (by simpa [C22.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C23.terms (by
      have h := p.upper_area.1
      norm_num [C23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C24.terms (by
      have h := p.upper_area.2
      norm_num [C24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [5, 34, 30], ⟨146, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [6, 30, 23], ⟨347, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [60, 49, 58, 55, 16], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [61, 38, 0, 44, 16], ⟨123, true, (28039/250000)⟩⟩, ⟨.polynomial 4, [40, 33, 39, 35, 7], ⟨347, true, (2259/20000)⟩⟩, ⟨.polynomial 5, [40, 33, 0, 35, 7], ⟨346, true, (61377/500000)⟩⟩, ⟨.polynomial 6, [38, 34, 37, 36, 8], ⟨356, true, (2993/25000)⟩⟩, ⟨.polynomial 7, [63, 42, 56, 3, 13], ⟨13, true, (109337/1000000)⟩⟩]
def state0 : List Endpoint := [⟨13, true, (109337/1000000)⟩, ⟨356, true, (2993/25000)⟩, ⟨346, true, (61377/500000)⟩, ⟨347, true, (2259/20000)⟩, ⟨123, true, (28039/250000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨347, false, (100899/200000)⟩, ⟨146, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [40, 30, 37, 34, 13], ⟨157, true, (2259/20000)⟩⟩, ⟨.polynomial 9, [60, 31, 57, 38, 7], ⟨17, true, (102863/1000000)⟩⟩, ⟨.polynomial 10, [45, 52, 31, 62, 43, 55, 11], ⟨46, true, (71839/500000)⟩⟩, ⟨.polynomial 11, [41, 48, 39, 50, 40, 49, 18], ⟨167, true, (63899/500000)⟩⟩, ⟨.polynomial 12, [48, 67, 62, 52, 65, 50, 25], ⟨256, true, (24299/200000)⟩⟩, ⟨.polynomial 13, [6, 35, 31, 48, 41, 39, 12], ⟨357, true, (126231/1000000)⟩⟩, ⟨.polynomial 14, [50, 2, 40, 42, 49, 32, 17], ⟨467, true, (104749/1000000)⟩⟩, ⟨.polynomial 15, [67, 4, 9], ⟨34, true, (44929/125000)⟩⟩]
def state1 : List Endpoint := [⟨34, true, (44929/125000)⟩, ⟨467, true, (104749/1000000)⟩, ⟨357, true, (126231/1000000)⟩, ⟨256, true, (24299/200000)⟩, ⟨167, true, (63899/500000)⟩, ⟨46, true, (71839/500000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨157, true, (2259/20000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [28, 68, 9], ⟨56, false, (26551/40000)⟩⟩, ⟨.polynomial 17, [65, 7, 39], ⟨14, true, (288863/1000000)⟩⟩, ⟨.polynomial 18, [58, 56, 12], ⟨234, true, (154377/500000)⟩⟩, ⟨.polynomial 19, [22, 12, 49], ⟨156, false, (26551/40000)⟩⟩, ⟨.polynomial 20, [50, 48, 8], ⟨137, true, (156899/500000)⟩⟩, ⟨.polynomial 21, [12, 39, 9], ⟨156, true, (83437/250000)⟩⟩, ⟨.polynomial 22, [3], ⟨123, true, (154377/500000)⟩⟩, ⟨.polynomial 23, [58], ⟨145, false, (153/500)⟩⟩]
def state2 : List Endpoint := [⟨145, false, (153/500)⟩, ⟨123, true, (154377/500000)⟩, ⟨156, true, (83437/250000)⟩, ⟨137, true, (156899/500000)⟩, ⟨156, false, (26551/40000)⟩, ⟨234, true, (154377/500000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨56, false, (26551/40000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [56], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [36, 52, 67, 77, 7, 60, 46], ⟨146, true, (347647/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [37, 53, 68, 78, 16, 5, 42], ⟨167, true, (130269/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [37, 52, 73, 75, 82, 65, 14], ⟨267, true, (97037/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [11, 46, 71, 74, 12, 64, 22], ⟨347, true, (156019/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [36, 23, 67, 69, 85, 21, 11], ⟨16, true, (122901/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [37, 24, 68, 70, 84, 81, 78], ⟨67, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [36, 5, 61, 25, 89, 88, 87], ⟨26, true, (25407/250000)⟩⟩]
def state3 : List Endpoint := [⟨26, true, (25407/250000)⟩, ⟨67, true, (119209/1000000)⟩, ⟨16, true, (122901/1000000)⟩, ⟨347, true, (156019/1000000)⟩, ⟨267, true, (97037/1000000)⟩, ⟨167, true, (130269/1000000)⟩, ⟨146, true, (347647/1000000)⟩, ⟨345, false, (153/500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [37, 6, 62, 26, 9, 71], ⟨126, true, (179221/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [38, 55, 12, 4, 91, 90, 89], ⟨27, true, (122113/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [39, 56, 13, 5, 66, 60], ⟨157, true, (117853/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [38, 13, 65, 28, 40, 61], ⟨146, false, (65067/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,9, true⟩, [39, 14, 66, 29, 40, 59, 36], ⟨469, false, (339503/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [40, 2, 16, 23, 70, 61, 58], ⟨478, true, (119787/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [40, 11, 66, 68, 73, 9], ⟨346, true, (64653/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [41, 12, 67, 69, 72, 60, 1], ⟨468, true, (125369/1000000)⟩⟩]
def state4 : List Endpoint := [⟨468, true, (125369/1000000)⟩, ⟨346, true, (64653/500000)⟩, ⟨478, true, (119787/1000000)⟩, ⟨469, false, (339503/500000)⟩, ⟨146, false, (65067/100000)⟩, ⟨157, true, (117853/1000000)⟩, ⟨27, true, (122113/1000000)⟩, ⟨126, true, (179221/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨468, true, (125369/1000000)⟩, ⟨346, true, (64653/500000)⟩, ⟨469, false, (339503/500000)⟩, ⟨146, false, (65067/100000)⟩, ⟨157, true, (117853/1000000)⟩, ⟨27, true, (122113/1000000)⟩, ⟨126, true, (179221/1000000)⟩, ⟨26, true, (25407/250000)⟩, ⟨67, true, (119209/1000000)⟩, ⟨16, true, (122901/1000000)⟩, ⟨267, true, (97037/1000000)⟩, ⟨167, true, (130269/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (154377/500000)⟩, ⟨156, false, (26551/40000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨467, true, (104749/1000000)⟩, ⟨357, true, (126231/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26747/50000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (549118407/3150050000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 20, 22, 25, 26, 43, 45, 46, 47, 48, 49, 51, 52, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 70, 72, 73, 75, 76, 77, 78, 79, 80, 82, 84, 86, 88, 92, 93, 96, 97, 98] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 11, 17, 34, 35, 31, 29], ⟨579, true, (3737/31250)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [3, 28, 33, 18, 17, 10, 51], ⟨17, true, (123921/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [17, 13, 32, 6, 46, 45, 3], ⟨347, true, (102233/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [18, 14, 33, 7, 39, 36, 3], ⟨478, true, (124807/1000000)⟩⟩, ⟨.polynomial 25, [57, 12, 43], ⟨37, true, (305209/1000000)⟩⟩, ⟨.polynomial 26, [57, 3, 39], ⟨14, true, (309921/1000000)⟩⟩, ⟨.polynomial 27, [54, 16, 45], ⟨237, true, (283037/1000000)⟩⟩, ⟨.polynomial 1, [27, 4, 41], ⟨137, false, (579029/1000000)⟩⟩]
def state5 : List Endpoint := [⟨137, false, (579029/1000000)⟩, ⟨237, true, (283037/1000000)⟩, ⟨14, true, (309921/1000000)⟩, ⟨37, true, (305209/1000000)⟩, ⟨478, true, (124807/1000000)⟩, ⟨347, true, (102233/500000)⟩, ⟨17, true, (123921/1000000)⟩, ⟨579, true, (3737/31250)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 28, [48, 47, 19], ⟨137, true, (316269/1000000)⟩⟩, ⟨.polynomial 29, [43, 5, 37], ⟨148, true, (310807/1000000)⟩⟩, ⟨.polynomial 30, [40, 9, 37], ⟨569, true, (19099/62500)⟩⟩, ⟨.polynomial 31, [25, 50, 4, 51, 3], ⟨236, true, (95049/1000000)⟩⟩, ⟨.polynomial 5, [55, 51, 9, 52, 4], ⟨346, true, (28861/200000)⟩⟩, ⟨.polynomial 6, [54, 52, 31, 53, 5], ⟨356, true, (6587/50000)⟩⟩, ⟨.polynomial 7, [69, 57, 8, 28, 35], ⟨13, true, (182809/1000000)⟩⟩, ⟨.polynomial 32, [0, 49, 9, 6, 35], ⟨17, true, (65613/500000)⟩⟩]
def state6 : List Endpoint := [⟨17, true, (65613/500000)⟩, ⟨13, true, (182809/1000000)⟩, ⟨356, true, (6587/50000)⟩, ⟨346, true, (28861/200000)⟩, ⟨236, true, (95049/1000000)⟩, ⟨569, true, (19099/62500)⟩, ⟨148, true, (310807/1000000)⟩, ⟨137, true, (316269/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 8, [57, 50, 7, 53, 36], ⟨157, true, (118201/1000000)⟩⟩, ⟨.polynomial 11, [57, 62, 56, 64, 8, 63, 39], ⟨167, true, (133049/1000000)⟩⟩, ⟨.polynomial 13, [4, 52, 48, 61, 57, 55, 21], ⟨357, true, (5427/40000)⟩⟩, ⟨.polynomial 17, [71, 3, 53], ⟨14, true, (158613/500000)⟩⟩, ⟨.polynomial 18, [8, 66, 7], ⟨234, true, (166177/500000)⟩⟩, ⟨.polynomial 33, [9, 31, 60], ⟨237, true, (142543/500000)⟩⟩, ⟨.polynomial 19, [41, 8, 62], ⟨156, false, (130351/200000)⟩⟩, ⟨.polynomial 20, [63, 62, 5], ⟨137, true, (319049/1000000)⟩⟩]
def state7 : List Endpoint := [⟨137, true, (319049/1000000)⟩, ⟨156, false, (130351/200000)⟩, ⟨237, true, (142543/500000)⟩, ⟨234, true, (166177/500000)⟩, ⟨14, true, (158613/500000)⟩, ⟨357, true, (5427/40000)⟩, ⟨167, true, (133049/1000000)⟩, ⟨157, true, (118201/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 21, [7, 54, 6], ⟨156, true, (1377/4000)⟩⟩, ⟨.polynomial 22, [4], ⟨123, true, (166177/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [51, 64, 75, 79, 6, 69, 16], ⟨146, true, (186879/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [52, 65, 76, 80, 79, 24, 23], ⟨467, true, (116149/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [53, 66, 77, 81, 12, 4, 56], ⟨167, true, (1357/10000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [53, 63, 13, 81, 36, 75, 35], ⟨267, true, (52357/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [52, 17, 76, 18, 35, 25, 82], ⟨67, true, (32317/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [51, 4, 71, 18, 5, 78], ⟨126, true, (198483/1000000)⟩⟩]
def state8 : List Endpoint := [⟨126, true, (198483/1000000)⟩, ⟨67, true, (32317/250000)⟩, ⟨267, true, (52357/500000)⟩, ⟨167, true, (1357/10000)⟩, ⟨467, true, (116149/1000000)⟩, ⟨146, true, (186879/500000)⟩, ⟨123, true, (166177/500000)⟩, ⟨156, true, (1377/4000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨126, true, (198483/1000000)⟩, ⟨67, true, (32317/250000)⟩, ⟨267, true, (52357/500000)⟩, ⟨167, true, (1357/10000)⟩, ⟨467, true, (116149/1000000)⟩, ⟨123, true, (166177/500000)⟩, ⟨156, true, (1377/4000)⟩, ⟨137, true, (319049/1000000)⟩, ⟨156, false, (130351/200000)⟩, ⟨237, true, (142543/500000)⟩, ⟨14, true, (158613/500000)⟩, ⟨357, true, (5427/40000)⟩, ⟨13, true, (182809/1000000)⟩, ⟨356, true, (6587/50000)⟩, ⟨346, true, (28861/200000)⟩, ⟨569, true, (19099/62500)⟩, ⟨148, true, (310807/1000000)⟩, ⟨137, false, (579029/1000000)⟩, ⟨347, true, (102233/500000)⟩, ⟨26, true, (25407/250000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26747/50000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (549118407/3150050000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 17, 18, 19, 21, 22, 24, 29, 39, 44, 45, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 86, 87, 88, 89] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [23, 35, 7, 18, 56, 55, 54], ⟨27, true, (122601/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [24, 36, 8, 19, 13, 11], ⟨17, true, (134869/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [25, 37, 9, 20, 44, 40], ⟨157, true, (118593/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [25, 9, 44, 16, 26, 41], ⟨146, false, (12773/20000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [26, 1, 11, 15, 47, 41, 20], ⟨478, true, (63357/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [22, 8, 45, 46, 10, 14], ⟨236, true, (99169/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [23, 9, 46, 47, 48, 17], ⟨356, true, (133257/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [24, 10, 47, 48, 50, 23, 2], ⟨468, true, (133397/1000000)⟩⟩]
def state9 : List Endpoint := [⟨468, true, (133397/1000000)⟩, ⟨356, true, (133257/1000000)⟩, ⟨236, true, (99169/1000000)⟩, ⟨478, true, (63357/500000)⟩, ⟨146, false, (12773/20000)⟩, ⟨157, true, (118593/1000000)⟩, ⟨17, true, (134869/1000000)⟩, ⟨27, true, (122601/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 11, 12, 43, 44, 41, 23], ⟨579, true, (30989/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [17, 12, 41, 6, 54, 53, 23], ⟨347, true, (41739/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [18, 13, 42, 7, 47, 26, 2], ⟨478, true, (131429/1000000)⟩⟩, ⟨.polynomial 26, [63, 9, 46], ⟨14, true, (320869/1000000)⟩⟩, ⟨.polynomial 27, [6, 14, 52], ⟨237, true, (296883/1000000)⟩⟩, ⟨.polynomial 1, [36, 3, 48], ⟨137, false, (1437/2500)⟩⟩, ⟨.polynomial 28, [55, 54, 17], ⟨137, true, (3217/10000)⟩⟩, ⟨.polynomial 29, [50, 4, 46], ⟨148, true, (317429/1000000)⟩⟩]
def state10 : List Endpoint := [⟨148, true, (317429/1000000)⟩, ⟨137, true, (3217/10000)⟩, ⟨137, false, (1437/2500)⟩, ⟨237, true, (296883/1000000)⟩, ⟨14, true, (320869/1000000)⟩, ⟨478, true, (131429/1000000)⟩, ⟨347, true, (41739/200000)⟩, ⟨579, true, (30989/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 30, [48, 7, 46], ⟨569, true, (77489/250000)⟩⟩, ⟨.polynomial 34, [70, 58, 29, 10, 39], ⟨36, true, (101429/1000000)⟩⟩, ⟨.polynomial 31, [23, 58, 5, 59, 4], ⟨236, true, (101807/1000000)⟩⟩, ⟨.polynomial 5, [63, 59, 9, 60, 5], ⟨346, true, (146051/1000000)⟩⟩, ⟨.polynomial 6, [62, 60, 31, 61, 6], ⟨356, true, (134237/1000000)⟩⟩, ⟨.polynomial 7, [75, 65, 9, 26, 45], ⟨13, true, (39061/200000)⟩⟩, ⟨.polynomial 32, [0, 57, 10, 7, 45], ⟨17, true, (138491/1000000)⟩⟩, ⟨.polynomial 8, [65, 58, 8, 61, 46], ⟨157, true, (118967/1000000)⟩⟩]
def state11 : List Endpoint := [⟨157, true, (118967/1000000)⟩, ⟨17, true, (138491/1000000)⟩, ⟨13, true, (39061/200000)⟩, ⟨356, true, (134237/1000000)⟩, ⟨346, true, (146051/1000000)⟩, ⟨236, true, (101807/1000000)⟩, ⟨36, true, (101429/1000000)⟩, ⟨569, true, (77489/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 13, [3, 59, 56, 68, 64, 62, 20], ⟨357, true, (4331/31250)⟩⟩, ⟨.polynomial 35, [7, 26, 65], ⟨37, true, (323697/1000000)⟩⟩, ⟨.polynomial 17, [78, 3, 61], ⟨14, true, (324491/1000000)⟩⟩, ⟨.polynomial 18, [8, 74, 7], ⟨234, true, (170429/500000)⟩⟩, ⟨.polynomial 33, [9, 30, 68], ⟨237, true, (299521/1000000)⟩⟩, ⟨.polynomial 19, [51, 8, 70], ⟨156, false, (324629/500000)⟩⟩, ⟨.polynomial 21, [6, 62, 33], ⟨156, true, (347667/1000000)⟩⟩, ⟨.polynomial 22, [3], ⟨123, true, (170429/500000)⟩⟩]
def state12 : List Endpoint := [⟨123, true, (170429/500000)⟩, ⟨156, true, (347667/1000000)⟩, ⟨156, false, (324629/500000)⟩, ⟨237, true, (299521/1000000)⟩, ⟨234, true, (170429/500000)⟩, ⟨14, true, (324491/1000000)⟩, ⟨37, true, (323697/1000000)⟩, ⟨357, true, (4331/31250)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [60, 71, 81, 14, 5, 76, 16], ⟨146, true, (189707/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [61, 72, 82, 15, 85, 23, 22], ⟨467, true, (23693/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [62, 73, 83, 16, 11, 19, 65], ⟨167, true, (68651/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [62, 70, 12, 87, 54, 82, 35], ⟨267, true, (107093/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [61, 16, 83, 17, 35, 10, 88], ⟨67, true, (66029/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [60, 4, 78, 17, 5, 85], ⟨126, true, (204309/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [61, 73, 23, 28, 94, 93, 92], ⟨27, true, (122847/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [62, 74, 24, 29, 17, 12], ⟨17, true, (6991/50000)⟩⟩]
def state13 : List Endpoint := [⟨17, true, (6991/50000)⟩, ⟨27, true, (122847/1000000)⟩, ⟨126, true, (204309/1000000)⟩, ⟨67, true, (66029/500000)⟩, ⟨267, true, (107093/1000000)⟩, ⟨167, true, (68651/500000)⟩, ⟨467, true, (23693/200000)⟩, ⟨146, true, (189707/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨17, true, (6991/50000)⟩, ⟨27, true, (122847/1000000)⟩, ⟨126, true, (204309/1000000)⟩, ⟨67, true, (66029/500000)⟩, ⟨267, true, (107093/1000000)⟩, ⟨167, true, (68651/500000)⟩, ⟨467, true, (23693/200000)⟩, ⟨123, true, (170429/500000)⟩, ⟨156, true, (347667/1000000)⟩, ⟨156, false, (324629/500000)⟩, ⟨237, true, (299521/1000000)⟩, ⟨357, true, (4331/31250)⟩, ⟨157, true, (118967/1000000)⟩, ⟨13, true, (39061/200000)⟩, ⟨356, true, (134237/1000000)⟩, ⟨346, true, (146051/1000000)⟩, ⟨569, true, (77489/250000)⟩, ⟨148, true, (317429/1000000)⟩, ⟨137, false, (1437/2500)⟩, ⟨478, true, (131429/1000000)⟩, ⟨26, true, (25407/250000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26747/50000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (549118407/3150050000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 15, 16, 18, 19, 20, 23, 24, 26, 29, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [23, 8, 42, 14, 24, 39], ⟨146, false, (636153/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [19, 6, 42, 43, 8, 11], ⟨236, true, (10361/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [20, 7, 43, 44, 45, 13], ⟨356, true, (134709/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [21, 8, 44, 45, 47, 20, 22], ⟨468, true, (135529/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 9, 10, 40, 41, 38, 20], ⟨579, true, (124717/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [14, 10, 38, 17, 51, 50, 20], ⟨347, true, (104677/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [15, 11, 39, 18, 44, 23, 2], ⟨478, true, (6647/50000)⟩⟩, ⟨.polynomial 26, [60, 7, 43], ⟨14, true, (16291/50000)⟩⟩]
def state14 : List Endpoint := [⟨14, true, (16291/50000)⟩, ⟨478, true, (6647/50000)⟩, ⟨347, true, (104677/500000)⟩, ⟨579, true, (124717/1000000)⟩, ⟨468, true, (135529/1000000)⟩, ⟨356, true, (134709/1000000)⟩, ⟨236, true, (10361/100000)⟩, ⟨146, false, (636153/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 27, [6, 12, 49], ⟨237, true, (303703/1000000)⟩⟩, ⟨.polynomial 1, [33, 3, 45], ⟨137, false, (574141/1000000)⟩⟩, ⟨.polynomial 28, [52, 51, 15], ⟨137, true, (161651/500000)⟩⟩, ⟨.polynomial 29, [47, 4, 43], ⟨148, true, (15947/50000)⟩⟩, ⟨.polynomial 30, [45, 7, 43], ⟨569, true, (310717/1000000)⟩⟩, ⟨.polynomial 34, [67, 55, 26, 10, 36], ⟨36, true, (103653/1000000)⟩⟩, ⟨.polynomial 31, [21, 55, 5, 56, 4], ⟨236, true, (52203/500000)⟩⟩, ⟨.polynomial 5, [60, 56, 9, 57, 5], ⟨346, true, (73163/500000)⟩⟩]
def state15 : List Endpoint := [⟨346, true, (73163/500000)⟩, ⟨236, true, (52203/500000)⟩, ⟨36, true, (103653/1000000)⟩, ⟨569, true, (310717/1000000)⟩, ⟨148, true, (15947/50000)⟩, ⟨137, true, (161651/500000)⟩, ⟨137, false, (574141/1000000)⟩, ⟨237, true, (303703/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 6, [59, 57, 27, 58, 6], ⟨356, true, (8429/62500)⟩⟩, ⟨.polynomial 7, [72, 62, 9, 24, 42], ⟨13, true, (25043/125000)⟩⟩, ⟨.polynomial 32, [0, 54, 10, 7, 42], ⟨17, true, (70719/500000)⟩⟩, ⟨.polynomial 8, [62, 55, 8, 58, 43], ⟨157, true, (14899/125000)⟩⟩, ⟨.polynomial 13, [3, 56, 53, 65, 61, 59, 19], ⟨357, true, (34807/250000)⟩⟩, ⟨.polynomial 35, [7, 24, 62], ⟨37, true, (328711/1000000)⟩⟩, ⟨.polynomial 17, [75, 3, 58], ⟨14, true, (163719/500000)⟩⟩, ⟨.polynomial 18, [8, 71, 7], ⟨234, true, (85933/250000)⟩⟩]
def state16 : List Endpoint := [⟨234, true, (85933/250000)⟩, ⟨14, true, (163719/500000)⟩, ⟨37, true, (328711/1000000)⟩, ⟨357, true, (34807/250000)⟩, ⟨157, true, (14899/125000)⟩, ⟨17, true, (70719/500000)⟩, ⟨13, true, (25043/125000)⟩, ⟨356, true, (8429/62500)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 33, [9, 28, 65], ⟨237, true, (304499/1000000)⟩⟩, ⟨.polynomial 19, [48, 8, 67], ⟨156, false, (648631/1000000)⟩⟩, ⟨.polynomial 21, [6, 59, 31], ⟨156, true, (174747/500000)⟩⟩, ⟨.polynomial 22, [3], ⟨123, true, (85933/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [57, 68, 78, 14, 5, 73, 16], ⟨146, true, (380913/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [58, 69, 79, 15, 82, 23, 22], ⟨467, true, (7437/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [59, 70, 80, 16, 11, 19, 62], ⟨167, true, (138037/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [59, 67, 12, 84, 51, 79, 33], ⟨267, true, (107813/1000000)⟩⟩]
def state17 : List Endpoint := [⟨267, true, (107813/1000000)⟩, ⟨167, true, (138037/1000000)⟩, ⟨467, true, (7437/62500)⟩, ⟨146, true, (380913/1000000)⟩, ⟨123, true, (85933/250000)⟩, ⟨156, true, (174747/500000)⟩, ⟨156, false, (648631/1000000)⟩, ⟨237, true, (304499/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [58, 16, 80, 17, 33, 10, 85], ⟨67, true, (132831/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [57, 4, 75, 17, 5, 82], ⟨126, true, (206141/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [58, 70, 23, 28, 91, 90, 89], ⟨27, true, (24599/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [59, 71, 24, 29, 17, 12], ⟨17, true, (28407/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [59, 9, 78, 19, 60, 75], ⟨146, false, (317763/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [27, 6, 78, 79, 9, 12], ⟨236, true, (105001/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [28, 7, 79, 80, 81, 17], ⟨356, true, (134967/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [29, 8, 80, 81, 83, 27, 32], ⟨468, true, (136067/1000000)⟩⟩]
def state18 : List Endpoint := [⟨468, true, (136067/1000000)⟩, ⟨356, true, (134967/1000000)⟩, ⟨236, true, (105001/1000000)⟩, ⟨146, false, (317763/500000)⟩, ⟨17, true, (28407/200000)⟩, ⟨27, true, (24599/200000)⟩, ⟨126, true, (206141/1000000)⟩, ⟨67, true, (132831/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨468, true, (136067/1000000)⟩, ⟨356, true, (134967/1000000)⟩, ⟨236, true, (105001/1000000)⟩, ⟨146, false, (317763/500000)⟩, ⟨17, true, (28407/200000)⟩, ⟨27, true, (24599/200000)⟩, ⟨126, true, (206141/1000000)⟩, ⟨67, true, (132831/1000000)⟩, ⟨267, true, (107813/1000000)⟩, ⟨167, true, (138037/1000000)⟩, ⟨467, true, (7437/62500)⟩, ⟨123, true, (85933/250000)⟩, ⟨156, false, (648631/1000000)⟩, ⟨357, true, (34807/250000)⟩, ⟨157, true, (14899/125000)⟩, ⟨13, true, (25043/125000)⟩, ⟨346, true, (73163/500000)⟩, ⟨569, true, (310717/1000000)⟩, ⟨148, true, (15947/50000)⟩, ⟨26, true, (25407/250000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26747/50000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (549118407/3150050000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 19, 20, 22, 24, 27, 28, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 9, 10, 35, 36, 33, 17], ⟨579, true, (124859/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [13, 10, 33, 15, 46, 45, 17], ⟨347, true, (26187/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [14, 11, 34, 16, 39, 20, 2], ⟨478, true, (33327/250000)⟩⟩, ⟨.polynomial 26, [55, 7, 38], ⟨14, true, (65607/200000)⟩⟩, ⟨.polynomial 27, [6, 12, 44], ⟨237, true, (152907/500000)⟩⟩, ⟨.polynomial 1, [28, 3, 40], ⟨137, false, (573999/1000000)⟩⟩, ⟨.polynomial 28, [47, 46, 15], ⟨137, true, (324037/1000000)⟩⟩, ⟨.polynomial 29, [42, 4, 38], ⟨148, true, (79827/250000)⟩⟩]
def state19 : List Endpoint := [⟨148, true, (79827/250000)⟩, ⟨137, true, (324037/1000000)⟩, ⟨137, false, (573999/1000000)⟩, ⟨237, true, (152907/500000)⟩, ⟨14, true, (65607/200000)⟩, ⟨478, true, (33327/250000)⟩, ⟨347, true, (26187/125000)⟩, ⟨579, true, (124859/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 30, [40, 7, 38], ⟨569, true, (310859/1000000)⟩⟩, ⟨.polynomial 34, [62, 50, 24, 10, 31], ⟨36, true, (52243/500000)⟩⟩, ⟨.polynomial 31, [21, 50, 5, 51, 4], ⟨236, true, (2631/25000)⟩⟩, ⟨.polynomial 5, [55, 51, 9, 52, 5], ⟨346, true, (29277/200000)⟩⟩, ⟨.polynomial 6, [54, 52, 25, 53, 6], ⟨356, true, (27/200)⟩⟩, ⟨.polynomial 7, [67, 57, 9, 24, 37], ⟨13, true, (202281/1000000)⟩⟩, ⟨.polynomial 32, [0, 49, 10, 7, 37], ⟨17, true, (8921/62500)⟩⟩, ⟨.polynomial 8, [57, 50, 8, 53, 38], ⟨157, true, (1864/15625)⟩⟩]
def state20 : List Endpoint := [⟨157, true, (1864/15625)⟩, ⟨17, true, (8921/62500)⟩, ⟨13, true, (202281/1000000)⟩, ⟨356, true, (27/200)⟩, ⟨346, true, (29277/200000)⟩, ⟨236, true, (2631/25000)⟩, ⟨36, true, (52243/500000)⟩, ⟨569, true, (310859/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 13, [3, 51, 48, 60, 56, 54, 19], ⟨357, true, (27877/200000)⟩⟩, ⟨.polynomial 35, [7, 24, 57], ⟨37, true, (330317/1000000)⟩⟩, ⟨.polynomial 17, [70, 3, 53], ⟨14, true, (10273/31250)⟩⟩, ⟨.polynomial 18, [8, 66, 7], ⟨234, true, (2757/8000)⟩⟩, ⟨.polynomial 33, [9, 28, 60], ⟨237, true, (306053/1000000)⟩⟩, ⟨.polynomial 19, [43, 8, 62], ⟨156, false, (129699/200000)⟩⟩, ⟨.polynomial 21, [6, 54, 31], ⟨156, true, (350333/1000000)⟩⟩, ⟨.polynomial 22, [3], ⟨123, true, (2757/8000)⟩⟩]
def state21 : List Endpoint := [⟨123, true, (2757/8000)⟩, ⟨156, true, (350333/1000000)⟩, ⟨156, false, (129699/200000)⟩, ⟨237, true, (306053/1000000)⟩, ⟨234, true, (2757/8000)⟩, ⟨14, true, (10273/31250)⟩, ⟨37, true, (330317/1000000)⟩, ⟨357, true, (27877/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [52, 63, 73, 14, 5, 68, 16], ⟨146, true, (95343/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [53, 64, 74, 15, 77, 23, 22], ⟨467, true, (5957/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [54, 65, 75, 16, 11, 19, 57], ⟨167, true, (69183/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [54, 62, 12, 79, 46, 74, 33], ⟨267, true, (108039/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [53, 16, 75, 17, 33, 10, 80], ⟨67, true, (133093/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [52, 4, 70, 17, 5, 77], ⟨126, true, (206709/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [53, 65, 23, 28, 86, 85, 84], ⟨27, true, (123063/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [54, 66, 24, 29, 17, 12], ⟨17, true, (28599/200000)⟩⟩]
def state22 : List Endpoint := [⟨17, true, (28599/200000)⟩, ⟨27, true, (123063/1000000)⟩, ⟨126, true, (206709/1000000)⟩, ⟨67, true, (133093/1000000)⟩, ⟨267, true, (108039/1000000)⟩, ⟨167, true, (69183/500000)⟩, ⟨467, true, (5957/50000)⟩, ⟨146, true, (95343/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [54, 9, 73, 19, 55, 70], ⟨146, false, (63539/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [27, 6, 73, 74, 9, 12], ⟨236, true, (105423/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [28, 7, 74, 75, 76, 17], ⟨356, true, (67513/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [29, 8, 75, 76, 78, 27, 32], ⟨468, true, (136197/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 9, 10, 71, 72, 69, 27], ⟨579, true, (124887/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [15, 10, 69, 21, 82, 81, 25], ⟨347, true, (26191/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [16, 11, 70, 22, 75, 30, 2], ⟨478, true, (133401/1000000)⟩⟩, ⟨.polynomial 26, [91, 7, 74], ⟨14, true, (65799/200000)⟩⟩]
def state23 : List Endpoint := [⟨14, true, (65799/200000)⟩, ⟨478, true, (133401/1000000)⟩, ⟨347, true, (26191/125000)⟩, ⟨579, true, (124887/1000000)⟩, ⟨468, true, (136197/1000000)⟩, ⟨356, true, (67513/500000)⟩, ⟨236, true, (105423/1000000)⟩, ⟨146, false, (63539/100000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨14, true, (65799/200000)⟩, ⟨478, true, (133401/1000000)⟩, ⟨347, true, (26191/125000)⟩, ⟨579, true, (124887/1000000)⟩, ⟨356, true, (67513/500000)⟩, ⟨236, true, (105423/1000000)⟩, ⟨146, false, (63539/100000)⟩, ⟨27, true, (123063/1000000)⟩, ⟨126, true, (206709/1000000)⟩, ⟨67, true, (133093/1000000)⟩, ⟨267, true, (108039/1000000)⟩, ⟨167, true, (69183/500000)⟩, ⟨123, true, (2757/8000)⟩, ⟨357, true, (27877/200000)⟩, ⟨13, true, (202281/1000000)⟩, ⟨26, true, (25407/250000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26747/50000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (549118407/3150050000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 16, 23, 26, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 27, [5, 10, 36], ⟨237, true, (153231/500000)⟩⟩, ⟨.polynomial 1, [20, 3, 32], ⟨137, false, (573967/1000000)⟩⟩, ⟨.polynomial 28, [39, 38, 13], ⟨137, true, (162183/500000)⟩⟩, ⟨.polynomial 29, [34, 4, 30], ⟨148, true, (319401/1000000)⟩⟩, ⟨.polynomial 30, [32, 7, 30], ⟨569, true, (310887/1000000)⟩⟩, ⟨.polynomial 34, [54, 42, 19, 9, 23], ⟨36, true, (52399/500000)⟩⟩, ⟨.polynomial 31, [18, 42, 5, 43, 4], ⟨236, true, (21099/200000)⟩⟩, ⟨.polynomial 5, [47, 43, 9, 44, 5], ⟨346, true, (73199/500000)⟩⟩]
def state24 : List Endpoint := [⟨346, true, (73199/500000)⟩, ⟨236, true, (21099/200000)⟩, ⟨36, true, (52399/500000)⟩, ⟨569, true, (310887/1000000)⟩, ⟨148, true, (319401/1000000)⟩, ⟨137, true, (162183/500000)⟩, ⟨137, false, (573967/1000000)⟩, ⟨237, true, (153231/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 6, [46, 44, 21, 45, 6], ⟨356, true, (135033/1000000)⟩⟩, ⟨.polynomial 7, [59, 49, 9, 21, 29], ⟨13, true, (12687/62500)⟩⟩, ⟨.polynomial 32, [0, 41, 10, 7, 29], ⟨17, true, (14329/100000)⟩⟩, ⟨.polynomial 8, [49, 42, 8, 45, 30], ⟨157, true, (59671/500000)⟩⟩, ⟨.polynomial 13, [3, 43, 40, 52, 48, 46, 18], ⟨357, true, (6971/50000)⟩⟩, ⟨.polynomial 35, [7, 22, 49], ⟨37, true, (330891/1000000)⟩⟩, ⟨.polynomial 17, [62, 3, 45], ⟨14, true, (32929/100000)⟩⟩, ⟨.polynomial 18, [8, 58, 7], ⟨234, true, (344893/1000000)⟩⟩]
def state25 : List Endpoint := [⟨234, true, (344893/1000000)⟩, ⟨14, true, (32929/100000)⟩, ⟨37, true, (330891/1000000)⟩, ⟨357, true, (6971/50000)⟩, ⟨157, true, (59671/500000)⟩, ⟨17, true, (14329/100000)⟩, ⟨13, true, (12687/62500)⟩, ⟨356, true, (135033/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 33, [9, 26, 52], ⟨237, true, (153267/500000)⟩⟩, ⟨.polynomial 19, [35, 8, 54], ⟨156, false, (324231/500000)⟩⟩, ⟨.polynomial 21, [6, 46, 29], ⟨156, true, (87677/250000)⟩⟩, ⟨.polynomial 22, [3], ⟨123, true, (344893/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [44, 55, 65, 14, 5, 60, 16], ⟨146, true, (95381/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [45, 56, 66, 15, 69, 23, 22], ⟨467, true, (7449/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [46, 57, 67, 16, 11, 19, 49], ⟨167, true, (34627/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [46, 54, 12, 71, 38, 66, 31], ⟨267, true, (108109/1000000)⟩⟩]
def state26 : List Endpoint := [⟨267, true, (108109/1000000)⟩, ⟨167, true, (34627/250000)⟩, ⟨467, true, (7449/62500)⟩, ⟨146, true, (95381/250000)⟩, ⟨123, true, (344893/1000000)⟩, ⟨156, true, (87677/250000)⟩, ⟨156, false, (324231/500000)⟩, ⟨237, true, (153267/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [45, 16, 67, 17, 31, 10, 72], ⟨67, true, (13319/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [44, 4, 62, 17, 5, 69], ⟨126, true, (103443/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [45, 57, 23, 28, 78, 77, 76], ⟨27, true, (61547/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [46, 58, 24, 29, 17, 12], ⟨17, true, (143399/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [46, 9, 65, 19, 47, 62], ⟨146, false, (635357/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [27, 6, 65, 66, 9, 12], ⟨236, true, (2111/20000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [28, 7, 66, 67, 68, 17], ⟨356, true, (135039/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [29, 8, 67, 68, 70, 27, 32], ⟨468, true, (136229/1000000)⟩⟩]
def state27 : List Endpoint := [⟨468, true, (136229/1000000)⟩, ⟨356, true, (135039/1000000)⟩, ⟨236, true, (2111/20000)⟩, ⟨146, false, (635357/1000000)⟩, ⟨17, true, (143399/1000000)⟩, ⟨27, true, (61547/500000)⟩, ⟨126, true, (103443/500000)⟩, ⟨67, true, (13319/100000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 9, 10, 63, 64, 61, 27], ⟨579, true, (124893/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [15, 10, 61, 21, 74, 73, 25], ⟨347, true, (209537/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [16, 11, 62, 22, 67, 30, 2], ⟨478, true, (5337/40000)⟩⟩, ⟨.polynomial 26, [83, 7, 66], ⟨14, true, (329399/1000000)⟩⟩, ⟨.polynomial 27, [6, 12, 72], ⟨237, true, (306659/1000000)⟩⟩, ⟨.polynomial 1, [56, 3, 68], ⟨137, false, (286979/500000)⟩⟩, ⟨.polynomial 28, [75, 74, 15], ⟨137, true, (81127/250000)⟩⟩, ⟨.polynomial 29, [70, 4, 66], ⟨148, true, (12777/40000)⟩⟩]
def state28 : List Endpoint := [⟨148, true, (12777/40000)⟩, ⟨137, true, (81127/250000)⟩, ⟨137, false, (286979/500000)⟩, ⟨237, true, (306659/1000000)⟩, ⟨14, true, (329399/1000000)⟩, ⟨478, true, (5337/40000)⟩, ⟨347, true, (209537/1000000)⟩, ⟨579, true, (124893/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨148, true, (12777/40000)⟩, ⟨137, true, (81127/250000)⟩, ⟨137, false, (286979/500000)⟩, ⟨237, true, (306659/1000000)⟩, ⟨14, true, (329399/1000000)⟩, ⟨478, true, (5337/40000)⟩, ⟨347, true, (209537/1000000)⟩, ⟨579, true, (124893/1000000)⟩, ⟨356, true, (135039/1000000)⟩, ⟨146, false, (635357/1000000)⟩, ⟨27, true, (61547/500000)⟩, ⟨126, true, (103443/500000)⟩, ⟨67, true, (13319/100000)⟩, ⟨267, true, (108109/1000000)⟩, ⟨167, true, (34627/250000)⟩, ⟨123, true, (344893/1000000)⟩, ⟨357, true, (6971/50000)⟩, ⟨13, true, (12687/62500)⟩, ⟨26, true, (25407/250000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26747/50000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (549118407/3150050000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 15, 16, 17, 20, 27, 30, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 30, [31, 7, 29], ⟨569, true, (310893/1000000)⟩⟩, ⟨.polynomial 34, [53, 41, 18, 9, 22], ⟨36, true, (10491/100000)⟩⟩, ⟨.polynomial 31, [17, 41, 5, 42, 4], ⟨236, true, (26393/250000)⟩⟩, ⟨.polynomial 5, [46, 42, 9, 43, 5], ⟨346, true, (73201/500000)⟩⟩, ⟨.polynomial 6, [45, 43, 20, 44, 6], ⟨356, true, (135041/1000000)⟩⟩, ⟨.polynomial 7, [58, 48, 9, 20, 28], ⟨13, true, (50813/250000)⟩⟩, ⟨.polynomial 32, [0, 40, 10, 7, 28], ⟨17, true, (897/6250)⟩⟩, ⟨.polynomial 8, [48, 41, 8, 44, 29], ⟨157, true, (59681/500000)⟩⟩]
def state29 : List Endpoint := [⟨157, true, (59681/500000)⟩, ⟨17, true, (897/6250)⟩, ⟨13, true, (50813/250000)⟩, ⟨356, true, (135041/1000000)⟩, ⟨346, true, (73201/500000)⟩, ⟨236, true, (26393/250000)⟩, ⟨36, true, (10491/100000)⟩, ⟨569, true, (310893/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 13, [3, 42, 39, 51, 47, 45, 17], ⟨357, true, (34857/250000)⟩⟩, ⟨.polynomial 35, [7, 21, 48], ⟨37, true, (3311/10000)⟩⟩, ⟨.polynomial 17, [61, 3, 44], ⟨14, true, (4119/12500)⟩⟩, ⟨.polynomial 18, [8, 57, 7], ⟨234, true, (172487/500000)⟩⟩, ⟨.polynomial 33, [9, 25, 51], ⟨237, true, (306681/1000000)⟩⟩, ⟨.polynomial 19, [34, 8, 53], ⟨156, false, (324227/500000)⟩⟩, ⟨.polynomial 21, [6, 45, 28], ⟨156, true, (35087/100000)⟩⟩, ⟨.polynomial 22, [3], ⟨123, true, (172487/500000)⟩⟩]
def state30 : List Endpoint := [⟨123, true, (172487/500000)⟩, ⟨156, true, (35087/100000)⟩, ⟨156, false, (324227/500000)⟩, ⟨237, true, (306681/1000000)⟩, ⟨234, true, (172487/500000)⟩, ⟨14, true, (4119/12500)⟩, ⟨37, true, (3311/10000)⟩, ⟨357, true, (34857/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [43, 54, 64, 14, 5, 59, 16], ⟨146, true, (190789/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [44, 55, 65, 15, 68, 23, 22], ⟨467, true, (119197/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [45, 56, 66, 16, 11, 19, 48], ⟨167, true, (17321/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [45, 53, 12, 70, 37, 65, 30], ⟨267, true, (108131/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [44, 16, 66, 17, 30, 10, 71], ⟨67, true, (66613/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [43, 4, 61, 17, 5, 68], ⟨126, true, (103471/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [44, 56, 23, 28, 77, 76, 75], ⟨27, true, (123107/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [45, 57, 24, 29, 17, 12], ⟨17, true, (28713/200000)⟩⟩]
def state31 : List Endpoint := [⟨17, true, (28713/200000)⟩, ⟨27, true, (123107/1000000)⟩, ⟨126, true, (103471/500000)⟩, ⟨67, true, (66613/500000)⟩, ⟨267, true, (108131/1000000)⟩, ⟨167, true, (17321/125000)⟩, ⟨467, true, (119197/1000000)⟩, ⟨146, true, (190789/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [45, 9, 64, 19, 76, 18], ⟨36, true, (104951/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [46, 10, 65, 20, 47, 62], ⟨146, false, (635349/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [28, 7, 65, 66, 10, 13], ⟨236, true, (105589/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [29, 8, 66, 67, 69, 27, 32], ⟨468, true, (68119/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 9, 10, 62, 63, 60, 27], ⟨579, true, (62447/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [15, 10, 60, 21, 73, 72, 25], ⟨347, true, (209539/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [16, 11, 61, 22, 66, 30, 2], ⟨478, true, (16679/125000)⟩⟩, ⟨.polynomial 25, [6, 10, 70], ⟨37, true, (331177/1000000)⟩⟩]
def state32 : List Endpoint := [⟨37, true, (331177/1000000)⟩, ⟨478, true, (16679/125000)⟩, ⟨347, true, (209539/1000000)⟩, ⟨579, true, (62447/500000)⟩, ⟨468, true, (68119/500000)⟩, ⟨236, true, (105589/1000000)⟩, ⟨146, false, (635349/1000000)⟩, ⟨36, true, (104951/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨37, true, (331177/1000000)⟩, ⟨478, true, (16679/125000)⟩, ⟨347, true, (209539/1000000)⟩, ⟨579, true, (62447/500000)⟩, ⟨236, true, (105589/1000000)⟩, ⟨146, false, (635349/1000000)⟩, ⟨36, true, (104951/1000000)⟩, ⟨17, true, (28713/200000)⟩, ⟨27, true, (123107/1000000)⟩, ⟨126, true, (103471/500000)⟩, ⟨267, true, (108131/1000000)⟩, ⟨167, true, (17321/125000)⟩, ⟨123, true, (172487/500000)⟩, ⟨357, true, (34857/250000)⟩, ⟨26, true, (25407/250000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26747/50000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 16, 23, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 26, [46, 7, 30], ⟨14, true, (65913/200000)⟩⟩, ⟨.polynomial 27, [5, 11, 35], ⟨237, true, (1917/6250)⟩⟩, ⟨.polynomial 1, [20, 4, 32], ⟨137, false, (143489/250000)⟩⟩, ⟨.polynomial 28, [38, 37, 14], ⟨137, true, (40571/125000)⟩⟩, ⟨.polynomial 29, [34, 5, 30], ⟨148, true, (39929/125000)⟩⟩, ⟨.polynomial 30, [32, 8, 30], ⟨569, true, (155447/500000)⟩⟩, ⟨.polynomial 31, [18, 40, 4, 41, 3], ⟨236, true, (26399/250000)⟩⟩, ⟨.polynomial 5, [45, 41, 9, 42, 4], ⟨346, true, (146403/1000000)⟩⟩]
def state33 : List Endpoint := [⟨346, true, (146403/1000000)⟩, ⟨236, true, (26399/250000)⟩, ⟨569, true, (155447/500000)⟩, ⟨148, true, (39929/125000)⟩, ⟨137, true, (40571/125000)⟩, ⟨137, false, (143489/250000)⟩, ⟨237, true, (1917/6250)⟩, ⟨14, true, (65913/200000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 6, [44, 42, 21, 43, 5], ⟨356, true, (135043/1000000)⟩⟩, ⟨.polynomial 7, [57, 47, 8, 21, 28], ⟨13, true, (50837/250000)⟩⟩, ⟨.polynomial 32, [0, 40, 9, 6, 28], ⟨17, true, (71807/500000)⟩⟩, ⟨.polynomial 36, [1, 39, 55, 47, 32], ⟨139, true, (63223/500000)⟩⟩, ⟨.polynomial 8, [48, 42, 8, 44, 30], ⟨157, true, (119371/1000000)⟩⟩, ⟨.polynomial 13, [4, 43, 40, 51, 47, 45, 18], ⟨357, true, (13943/100000)⟩⟩, ⟨.polynomial 17, [60, 3, 44], ⟨14, true, (164807/500000)⟩⟩, ⟨.polynomial 18, [8, 56, 7], ⟨234, true, (344999/1000000)⟩⟩]
def state34 : List Endpoint := [⟨234, true, (344999/1000000)⟩, ⟨14, true, (164807/500000)⟩, ⟨357, true, (13943/100000)⟩, ⟨157, true, (119371/1000000)⟩, ⟨139, true, (63223/500000)⟩, ⟨17, true, (71807/500000)⟩, ⟨13, true, (50837/250000)⟩, ⟨356, true, (135043/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 33, [9, 26, 50], ⟨237, true, (306727/1000000)⟩⟩, ⟨.polynomial 19, [34, 8, 52], ⟨156, false, (162113/250000)⟩⟩, ⟨.polynomial 21, [5, 45, 29], ⟨156, true, (350939/1000000)⟩⟩, ⟨.polynomial 22, [3], ⟨123, true, (344999/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [44, 6, 65, 20, 64, 8, 48], ⟨179, true, (24137/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [44, 54, 64, 27, 6, 59, 16], ⟨146, true, (190799/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [45, 55, 65, 28, 11, 18, 48], ⟨167, true, (138593/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [45, 53, 12, 69, 37, 64, 32], ⟨267, true, (54069/500000)⟩⟩]
def state35 : List Endpoint := [⟨267, true, (54069/500000)⟩, ⟨167, true, (138593/1000000)⟩, ⟨146, true, (190799/500000)⟩, ⟨179, true, (24137/250000)⟩, ⟨123, true, (344999/1000000)⟩, ⟨156, true, (350939/1000000)⟩, ⟨156, false, (162113/250000)⟩, ⟨237, true, (306727/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [44, 16, 65, 17, 32, 24, 70], ⟨67, true, (3331/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [43, 3, 60, 17, 5, 67], ⟨126, true, (206961/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [44, 56, 22, 28, 16, 11], ⟨17, true, (143633/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [44, 8, 62, 18, 74, 17], ⟨36, true, (52483/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [45, 9, 63, 19, 46, 60], ⟨146, false, (635347/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [26, 6, 63, 64, 9, 12], ⟨236, true, (105601/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [27, 7, 64, 65, 67, 25, 31], ⟨468, true, (1703/12500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [13, 8, 58, 18, 70, 69, 23], ⟨347, true, (10477/50000)⟩⟩]
def state36 : List Endpoint := [⟨347, true, (10477/50000)⟩, ⟨468, true, (1703/12500)⟩, ⟨236, true, (105601/1000000)⟩, ⟨146, false, (635347/1000000)⟩, ⟨36, true, (52483/500000)⟩, ⟨17, true, (143633/1000000)⟩, ⟨126, true, (206961/1000000)⟩, ⟨67, true, (3331/25000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [14, 9, 59, 19, 63, 27, 1], ⟨478, true, (66717/500000)⟩⟩, ⟨.polynomial 25, [5, 8, 67], ⟨37, true, (165603/500000)⟩⟩, ⟨.polynomial 26, [80, 7, 64], ⟨14, true, (329633/1000000)⟩⟩, ⟨.polynomial 27, [5, 11, 69], ⟨237, true, (306739/1000000)⟩⟩, ⟨.polynomial 1, [54, 4, 66], ⟨137, false, (114791/200000)⟩⟩, ⟨.polynomial 28, [72, 71, 14], ⟨137, true, (324593/1000000)⟩⟩, ⟨.polynomial 29, [68, 5, 64], ⟨148, true, (159717/500000)⟩⟩, ⟨.polynomial 31, [19, 73, 3, 74, 2], ⟨236, true, (105603/1000000)⟩⟩]
def state37 : List Endpoint := [⟨236, true, (105603/1000000)⟩, ⟨148, true, (159717/500000)⟩, ⟨137, true, (324593/1000000)⟩, ⟨137, false, (114791/200000)⟩, ⟨237, true, (306739/1000000)⟩, ⟨14, true, (329633/1000000)⟩, ⟨37, true, (165603/500000)⟩, ⟨478, true, (66717/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨236, true, (105603/1000000)⟩, ⟨148, true, (159717/500000)⟩, ⟨137, true, (324593/1000000)⟩, ⟨137, false, (114791/200000)⟩, ⟨14, true, (329633/1000000)⟩, ⟨37, true, (165603/500000)⟩, ⟨478, true, (66717/500000)⟩, ⟨347, true, (10477/50000)⟩, ⟨146, false, (635347/1000000)⟩, ⟨36, true, (52483/500000)⟩, ⟨126, true, (206961/1000000)⟩, ⟨267, true, (54069/500000)⟩, ⟨167, true, (138593/1000000)⟩, ⟨179, true, (24137/250000)⟩, ⟨123, true, (344999/1000000)⟩, ⟨156, false, (162113/250000)⟩, ⟨357, true, (13943/100000)⟩, ⟨356, true, (135043/1000000)⟩, ⟨346, true, (146403/1000000)⟩, ⟨569, true, (155447/500000)⟩, ⟨26, true, (25407/250000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26747/50000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 5, 6, 7, 8, 11, 12, 14, 16, 17, 19, 20, 22, 26, 31, 32, 34, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 7, [52, 43, 4, 14, 25], ⟨13, true, (25423/125000)⟩⟩, ⟨.polynomial 32, [0, 36, 5, 3, 25], ⟨17, true, (143653/1000000)⟩⟩, ⟨.polynomial 36, [1, 35, 50, 43, 28], ⟨139, true, (126451/1000000)⟩⟩, ⟨.polynomial 8, [44, 38, 5, 40, 27], ⟨157, true, (59687/500000)⟩⟩, ⟨.polynomial 37, [50, 34, 14, 38, 49, 17, 12], ⟨279, true, (122729/1000000)⟩⟩, ⟨.polynomial 17, [55, 3, 40], ⟨14, true, (329653/1000000)⟩⟩, ⟨.polynomial 18, [6, 51, 24], ⟨234, true, (172503/500000)⟩⟩, ⟨.polynomial 33, [7, 18, 46], ⟨237, true, (306741/1000000)⟩⟩]
def state38 : List Endpoint := [⟨237, true, (306741/1000000)⟩, ⟨234, true, (172503/500000)⟩, ⟨14, true, (329653/1000000)⟩, ⟨279, true, (122729/1000000)⟩, ⟨157, true, (59687/500000)⟩, ⟨139, true, (126451/1000000)⟩, ⟨17, true, (143653/1000000)⟩, ⟨13, true, (25423/125000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 38, [52, 3, 42], ⟨249, true, (308729/1000000)⟩⟩, ⟨.polynomial 21, [5, 41, 21], ⟨156, true, (350967/1000000)⟩⟩, ⟨.polynomial 22, [3], ⟨123, true, (172503/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [40, 27, 60, 16, 59, 8, 44], ⟨179, true, (96549/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [40, 50, 59, 21, 6, 55, 13], ⟨146, true, (76321/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [41, 51, 60, 22, 63, 20, 19], ⟨467, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [42, 52, 61, 23, 12, 16, 45], ⟨167, true, (34651/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [42, 50, 13, 65, 35, 60, 25], ⟨267, true, (5407/50000)⟩⟩]
def state39 : List Endpoint := [⟨267, true, (5407/50000)⟩, ⟨167, true, (34651/250000)⟩, ⟨467, true, (119203/1000000)⟩, ⟨146, true, (76321/200000)⟩, ⟨179, true, (96549/1000000)⟩, ⟨123, true, (172503/500000)⟩, ⟨156, true, (350967/1000000)⟩, ⟨249, true, (308729/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [40, 3, 56, 34, 5, 62], ⟨126, true, (206967/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [41, 52, 19, 24, 16, 11], ⟨17, true, (7183/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [41, 8, 58, 35, 69, 17], ⟨36, true, (26243/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [22, 4, 58, 59, 8, 11], ⟨236, true, (26401/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [23, 5, 59, 60, 62, 21, 26], ⟨468, true, (136241/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [36, 6, 53, 17, 57, 22, 0], ⟨478, true, (26687/200000)⟩⟩, ⟨.polynomial 26, [72, 4, 57], ⟨14, true, (16483/50000)⟩⟩, ⟨.polynomial 27, [3, 7, 62], ⟨237, true, (38343/125000)⟩⟩]
def state40 : List Endpoint := [⟨237, true, (38343/125000)⟩, ⟨14, true, (16483/50000)⟩, ⟨478, true, (26687/200000)⟩, ⟨468, true, (136241/1000000)⟩, ⟨236, true, (26401/250000)⟩, ⟨36, true, (26243/250000)⟩, ⟨17, true, (7183/50000)⟩, ⟨126, true, (206967/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨237, true, (38343/125000)⟩, ⟨14, true, (16483/50000)⟩, ⟨478, true, (26687/200000)⟩, ⟨36, true, (26243/250000)⟩, ⟨126, true, (206967/1000000)⟩, ⟨267, true, (5407/50000)⟩, ⟨167, true, (34651/250000)⟩, ⟨467, true, (119203/1000000)⟩, ⟨179, true, (96549/1000000)⟩, ⟨123, true, (172503/500000)⟩, ⟨249, true, (308729/1000000)⟩, ⟨137, false, (114791/200000)⟩, ⟨146, false, (635347/1000000)⟩, ⟨346, true, (146403/1000000)⟩, ⟨569, true, (155447/500000)⟩, ⟨26, true, (25407/250000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26747/50000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 5, 7, 8, 9, 10, 12, 13, 15, 27, 32, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 74, 76] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 28, [32, 31, 6], ⟨137, true, (81151/250000)⟩⟩, ⟨.polynomial 29, [29, 3, 25], ⟨148, true, (63887/200000)⟩⟩, ⟨.polynomial 39, [9, 29, 25], ⟨469, true, (305203/1000000)⟩⟩, ⟨.polynomial 31, [12, 34, 3, 35, 14], ⟨236, true, (21121/200000)⟩⟩, ⟨.polynomial 7, [45, 39, 5, 13, 23], ⟨13, true, (203397/1000000)⟩⟩, ⟨.polynomial 32, [0, 33, 6, 4, 23], ⟨17, true, (35917/250000)⟩⟩, ⟨.polynomial 36, [1, 32, 45, 39, 26], ⟨139, true, (126453/1000000)⟩⟩, ⟨.polynomial 8, [40, 35, 6, 36, 25], ⟨157, true, (7461/62500)⟩⟩]
def state41 : List Endpoint := [⟨157, true, (7461/62500)⟩, ⟨139, true, (126453/1000000)⟩, ⟨17, true, (35917/250000)⟩, ⟨13, true, (203397/1000000)⟩, ⟨236, true, (21121/200000)⟩, ⟨469, true, (305203/1000000)⟩, ⟨148, true, (63887/200000)⟩, ⟨137, true, (81151/250000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 40, [44, 1, 5, 17, 18, 40, 26], ⟨269, true, (41577/250000)⟩⟩, ⟨.polynomial 37, [46, 32, 13, 36, 45, 17, 21], ⟨279, true, (12273/100000)⟩⟩, ⟨.polynomial 17, [50, 4, 38], ⟨14, true, (82417/250000)⟩⟩, ⟨.polynomial 18, [7, 47, 24], ⟨234, true, (21563/62500)⟩⟩, ⟨.polynomial 33, [8, 17, 43], ⟨237, true, (61349/200000)⟩⟩, ⟨.polynomial 21, [5, 38, 19], ⟨156, true, (17549/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [36, 44, 52, 17, 3, 49, 12], ⟨146, true, (47701/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [36, 43, 9, 55, 30, 51, 19], ⟨267, true, (108141/1000000)⟩⟩]
def state42 : List Endpoint := [⟨267, true, (108141/1000000)⟩, ⟨146, true, (47701/125000)⟩, ⟨156, true, (17549/50000)⟩, ⟨237, true, (61349/200000)⟩, ⟨234, true, (21563/62500)⟩, ⟨14, true, (82417/250000)⟩, ⟨279, true, (12273/100000)⟩, ⟨269, true, (41577/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5]), (-1,[0]), ((-82417/250000),[])]
def factor1 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-21563/62500),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor3 : Polynomial := [((-347/500),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor4 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-63887/200000),[])]
def factor5 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-21121/200000),[])]
def factor8 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-155447/500000),[])]
def factor9 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-17549/50000),[])]
def factor10 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-61349/200000),[])]
def factor11 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-108141/1000000),[])]
def factor12 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-41577/250000),[])]
def factor15 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-12273/100000),[])]
def factor16 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-47701/125000),[])]
def factor17 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5]),(-1,[3])]
def factor20 : Polynomial := [(1,[2]),(-1,[4])]
def factor21 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation22
def factor22 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state42, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨14, true, (82417/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((82417/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (21563/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((21563/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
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
  · have he := hb (⟨345, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (63887/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((63887/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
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
  · have he := hb (⟨236, true, (21121/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((21121/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (155447/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((155447/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (17549/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((17549/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (61349/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((61349/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (108141/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((108141/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (41577/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((41577/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (12273/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((12273/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (47701/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((47701/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation22.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation22.rel.index facts true).getD [] = (CoordinateRelation22.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.rel.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((31/251),(546827/1000000)), ((31/251),(470329/1000000)), ((267969/500000),(220/251)), ((26799/50000),(220/251)), ((26799/50000),(220/251)), ((26799/50000),(220/251)), ((369857/1000000),(731917/1000000)), ((140247/1000000),(115331/250000)), ((49247/200000),(731923/1000000)), ((40737/100000),(156699/200000)), ((353643/500000),1), ((31/251),(27853/50000)), ((31/251),(257443/500000)), ((44211/62500),1)]

def box0 : Box := [((31/251),(546827/1000000)), ((31/251),(60359/125000)), ((267153/500000),(220/251)), ((535603/1000000),(220/251)), ((107069/200000),(220/251)), ((26747/50000),(220/251)), ((8067/31250),(91949/125000)), ((140247/1000000),(4697/8000)), ((113017/500000),(147117/200000)), ((370523/1000000),(156699/200000)), ((706031/1000000),1), ((31/251),(27853/50000)), ((31/251),(521797/1000000)), ((28263/40000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(546827/1000000)⟩, ⟨1,1,false,(60359/125000)⟩, ⟨2,10,true,(706031/1000000)⟩, ⟨3,4,true,(107069/200000)⟩, ⟨4,11,false,(27853/50000)⟩, ⟨5,3,true,(535603/1000000)⟩, ⟨6,13,true,(28263/40000)⟩, ⟨7,7,true,(140247/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(546827/1000000)), ((31/251),(60359/125000)), ((267153/500000),(220/251)), ((535603/1000000),(220/251)), ((107069/200000),(220/251)), ((26747/50000),(220/251)), ((289813/1000000),(732573/1000000)), ((140247/1000000),(57971/100000)), ((49247/200000),(732081/1000000)), ((40737/100000),(156699/200000)), ((706031/1000000),1), ((31/251),(27853/50000)), ((31/251),(257443/500000)), ((28263/40000),1)]
def cutGroup1 : List Cut := [⟨8,12,false,(257443/500000)⟩, ⟨9,7,false,(57971/100000)⟩, ⟨10,9,true,(40737/100000)⟩, ⟨11,6,true,(139941/500000)⟩, ⟨12,6,false,(732573/1000000)⟩, ⟨13,8,false,(732081/1000000)⟩, ⟨14,6,true,(289813/1000000)⟩, ⟨15,8,true,(49247/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(546827/1000000)), ((31/251),(470329/1000000)), ((107069/200000),(220/251)), ((535603/1000000),(220/251)), ((535603/1000000),(220/251)), ((535603/1000000),(220/251)), ((369857/1000000),(732573/1000000)), ((140247/1000000),(115331/250000)), ((49247/200000),(732081/1000000)), ((40737/100000),(156699/200000)), ((706923/1000000),1), ((31/251),(27853/50000)), ((31/251),(257443/500000)), ((28263/40000),1)]
def cutGroup2 : List Cut := [⟨16,7,false,(494887/1000000)⟩, ⟨17,7,false,(115331/250000)⟩, ⟨18,6,true,(369857/1000000)⟩, ⟨19,5,true,(535603/1000000)⟩, ⟨20,2,true,(107069/200000)⟩, ⟨21,4,true,(535603/1000000)⟩, ⟨22,1,false,(470329/1000000)⟩, ⟨2,10,true,(706923/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(546827/1000000)), ((31/251),(470329/1000000)), ((535767/1000000),(220/251)), ((8373/15625),(220/251)), ((8373/15625),(220/251)), ((8373/15625),(220/251)), ((369857/1000000),(146389/200000)), ((140247/1000000),(115331/250000)), ((49247/200000),(731923/1000000)), ((40737/100000),(156699/200000)), ((706923/1000000),1), ((31/251),(27853/50000)), ((31/251),(257443/500000)), ((141429/200000),1)]
def cutGroup3 : List Cut := [⟨3,4,true,(535767/1000000)⟩, ⟨5,3,true,(8373/15625)⟩, ⟨6,13,true,(141429/200000)⟩, ⟨12,6,false,(146389/200000)⟩, ⟨13,8,false,(731923/1000000)⟩, ⟨19,5,true,(8373/15625)⟩, ⟨20,2,true,(535767/1000000)⟩, ⟨21,4,true,(8373/15625)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def cutGroup4 : List Cut := [⟨2,10,true,(353643/500000)⟩, ⟨3,4,true,(267969/500000)⟩, ⟨5,3,true,(26799/50000)⟩, ⟨6,13,true,(44211/62500)⟩, ⟨12,6,false,(731917/1000000)⟩, ⟨19,5,true,(26799/50000)⟩, ⟨20,2,true,(267969/500000)⟩, ⟨21,4,true,(26799/50000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state42, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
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
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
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
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  exact coordinate_bounds p hbox hs hstate42


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (1,8,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-623218906519/50200000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-1318083967271/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((5547319952987/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,6) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((120960089277/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-20541256163/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (4,6,9) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((10220488980561/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (5,6,8) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  let tb14 := (Bracket.fact (7,8,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: tb6
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩]) ht6 (by rfl)
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,8,2) false) :: tb14
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht14 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (1,8,7) true) := by
    have hp : InTriangle (W 6) (W 8) (W 1) (W 3) := ⟨Bracket.read_sound (b := (8,1,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (1,3,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (3,8,6)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 8) (W 1) (W 3) := by
      intro hq
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (1,8,7) true
    change 0 < sarea (W 1) (W 8) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (1,8,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨149, false, (23201/50000)⟩, ⟨138, false, (69/100)⟩, ⟨137, false, (7645980923727/12550000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26005433211/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (411273663349/627500000000)⟩, ⟨38, false, (139504837/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52654860887/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26799/50000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (549523019/3150050000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (23201/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((23201/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,7) false (7645980923727/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((7645980923727/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (26005433211/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((26005433211/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (411273663349/627500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((411273663349/627500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (139504837/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((139504837/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52654860887/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52654860887/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (26799/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-26799/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (549523019/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-549523019/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(-1,[345, 137]), (-1,[134, 357]), (1,[347, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (1,[346, 137]), (-1,[347, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (-1,[367, 145]), (1,[357, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨3,2,1,6,7⟩
def clause : Clause := [[(-1,[123, 367]), (1,[236, 137]), (-1,[237, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (-1,[14, 137]), (1,[17, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 7 9 2 4 1 6
def clause : Clause := [[(-1,[124, 679]), (1,[146, 279]), (-1,[126, 479]), (-1,[246, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    signed_clause hs C22.terms (by simpa [C22.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C23.terms (by
      have h := p.upper_area.1
      norm_num [C23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C24.terms (by
      have h := p.upper_area.2
      norm_num [C24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [5, 34, 30], ⟨146, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [6, 30, 23], ⟨347, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [60, 49, 58, 55, 16], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [61, 38, 0, 44, 16], ⟨123, true, (112633/1000000)⟩⟩, ⟨.polynomial 4, [40, 33, 39, 35, 7], ⟨347, true, (2259/20000)⟩⟩, ⟨.polynomial 5, [40, 33, 0, 35, 7], ⟨346, true, (123179/1000000)⟩⟩, ⟨.polynomial 6, [38, 34, 37, 36, 8], ⟨356, true, (60067/500000)⟩⟩, ⟨.polynomial 7, [63, 42, 56, 3, 13], ⟨13, true, (109489/1000000)⟩⟩]
def state0 : List Endpoint := [⟨13, true, (109489/1000000)⟩, ⟨356, true, (60067/500000)⟩, ⟨346, true, (123179/1000000)⟩, ⟨347, true, (2259/20000)⟩, ⟨123, true, (112633/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨347, false, (100899/200000)⟩, ⟨146, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [40, 30, 37, 34, 13], ⟨157, true, (2259/20000)⟩⟩, ⟨.polynomial 9, [60, 31, 57, 38, 7], ⟨17, true, (102863/1000000)⟩⟩, ⟨.polynomial 10, [45, 52, 31, 62, 43, 55, 11], ⟨46, true, (71839/500000)⟩⟩, ⟨.polynomial 11, [41, 48, 39, 50, 40, 49, 18], ⟨167, true, (15993/125000)⟩⟩, ⟨.polynomial 12, [48, 67, 62, 52, 65, 50, 25], ⟨256, true, (30503/250000)⟩⟩, ⟨.polynomial 13, [6, 35, 31, 48, 41, 39, 12], ⟨357, true, (63143/500000)⟩⟩, ⟨.polynomial 14, [50, 2, 40, 42, 49, 32, 17], ⟨467, true, (104769/1000000)⟩⟩, ⟨.polynomial 15, [67, 4, 9], ⟨34, true, (359857/1000000)⟩⟩]
def state1 : List Endpoint := [⟨34, true, (359857/1000000)⟩, ⟨467, true, (104769/1000000)⟩, ⟨357, true, (63143/500000)⟩, ⟨256, true, (30503/250000)⟩, ⟨167, true, (15993/125000)⟩, ⟨46, true, (71839/500000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨157, true, (2259/20000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [28, 68, 9], ⟨56, false, (663361/1000000)⟩⟩, ⟨.polynomial 17, [65, 7, 39], ⟨14, true, (288863/1000000)⟩⟩, ⟨.polynomial 18, [58, 56, 12], ⟨234, true, (309179/1000000)⟩⟩, ⟨.polynomial 19, [22, 12, 49], ⟨156, false, (663361/1000000)⟩⟩, ⟨.polynomial 20, [50, 48, 8], ⟨137, true, (39243/125000)⟩⟩, ⟨.polynomial 21, [12, 39, 9], ⟨156, true, (166947/500000)⟩⟩, ⟨.polynomial 22, [3], ⟨123, true, (309179/1000000)⟩⟩, ⟨.polynomial 23, [58], ⟨145, false, (153/500)⟩⟩]
def state2 : List Endpoint := [⟨145, false, (153/500)⟩, ⟨123, true, (309179/1000000)⟩, ⟨156, true, (166947/500000)⟩, ⟨137, true, (39243/125000)⟩, ⟨156, false, (663361/1000000)⟩, ⟨234, true, (309179/1000000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨56, false, (663361/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [56], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [36, 52, 67, 77, 7, 60, 46], ⟨146, true, (350091/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [37, 53, 68, 78, 16, 5, 42], ⟨167, true, (6581/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [37, 52, 73, 75, 82, 65, 14], ⟨267, true, (24279/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [11, 46, 71, 74, 12, 64, 22], ⟨347, true, (31281/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [36, 23, 67, 69, 85, 21, 11], ⟨16, true, (61461/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [37, 24, 68, 70, 84, 81, 78], ⟨67, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [36, 5, 61, 25, 89, 88, 87], ⟨26, true, (50821/500000)⟩⟩]
def state3 : List Endpoint := [⟨26, true, (50821/500000)⟩, ⟨67, true, (119209/1000000)⟩, ⟨16, true, (61461/500000)⟩, ⟨347, true, (31281/200000)⟩, ⟨267, true, (24279/250000)⟩, ⟨167, true, (6581/50000)⟩, ⟨146, true, (350091/1000000)⟩, ⟨345, false, (153/500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [37, 6, 62, 26, 9, 71], ⟨126, true, (90181/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [38, 55, 12, 4, 91, 90, 89], ⟨27, true, (122173/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [39, 56, 13, 5, 66, 60], ⟨157, true, (58937/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [38, 13, 65, 28, 40, 61], ⟨146, false, (40641/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,9, true⟩, [39, 14, 66, 29, 40, 59, 36], ⟨469, false, (678541/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [40, 2, 16, 23, 70, 61, 58], ⟨478, true, (119799/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [40, 11, 66, 68, 73, 9], ⟨346, true, (129813/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [41, 12, 67, 69, 72, 60, 1], ⟨468, true, (125483/1000000)⟩⟩]
def state4 : List Endpoint := [⟨468, true, (125483/1000000)⟩, ⟨346, true, (129813/1000000)⟩, ⟨478, true, (119799/1000000)⟩, ⟨469, false, (678541/1000000)⟩, ⟨146, false, (40641/62500)⟩, ⟨157, true, (58937/500000)⟩, ⟨27, true, (122173/1000000)⟩, ⟨126, true, (90181/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨468, true, (125483/1000000)⟩, ⟨346, true, (129813/1000000)⟩, ⟨469, false, (678541/1000000)⟩, ⟨146, false, (40641/62500)⟩, ⟨157, true, (58937/500000)⟩, ⟨27, true, (122173/1000000)⟩, ⟨126, true, (90181/500000)⟩, ⟨26, true, (50821/500000)⟩, ⟨67, true, (119209/1000000)⟩, ⟨16, true, (61461/500000)⟩, ⟨267, true, (24279/250000)⟩, ⟨167, true, (6581/50000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (309179/1000000)⟩, ⟨156, false, (663361/1000000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨467, true, (104769/1000000)⟩, ⟨357, true, (63143/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (139504837/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26799/50000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (549523019/3150050000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 20, 22, 25, 26, 43, 45, 46, 47, 48, 49, 51, 52, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 70, 72, 73, 75, 76, 77, 78, 79, 80, 82, 84, 86, 88, 92, 93, 96, 97, 98] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 11, 17, 34, 35, 31, 29], ⟨579, true, (119601/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [3, 28, 33, 18, 17, 10, 51], ⟨17, true, (24789/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [17, 13, 32, 6, 46, 45, 3], ⟨347, true, (204607/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [18, 14, 33, 7, 39, 36, 3], ⟨478, true, (7803/62500)⟩⟩, ⟨.polynomial 25, [57, 12, 43], ⟨37, true, (305209/1000000)⟩⟩, ⟨.polynomial 26, [57, 3, 39], ⟨14, true, (61989/200000)⟩⟩, ⟨.polynomial 27, [54, 16, 45], ⟨237, true, (70779/250000)⟩⟩, ⟨.polynomial 1, [27, 4, 41], ⟨137, false, (72361/125000)⟩⟩]
def state5 : List Endpoint := [⟨137, false, (72361/125000)⟩, ⟨237, true, (70779/250000)⟩, ⟨14, true, (61989/200000)⟩, ⟨37, true, (305209/1000000)⟩, ⟨478, true, (7803/62500)⟩, ⟨347, true, (204607/1000000)⟩, ⟨17, true, (24789/200000)⟩, ⟨579, true, (119601/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 28, [48, 47, 19], ⟨137, true, (15881/50000)⟩⟩, ⟨.polynomial 29, [43, 5, 37], ⟨148, true, (4857/15625)⟩⟩, ⟨.polynomial 30, [40, 9, 37], ⟨569, true, (305601/1000000)⟩⟩, ⟨.polynomial 31, [25, 50, 4, 51, 3], ⟨236, true, (95153/1000000)⟩⟩, ⟨.polynomial 5, [55, 51, 9, 52, 4], ⟨346, true, (144363/1000000)⟩⟩, ⟨.polynomial 6, [54, 52, 31, 53, 5], ⟨356, true, (131781/1000000)⟩⟩, ⟨.polynomial 7, [69, 57, 8, 28, 35], ⟨13, true, (22871/125000)⟩⟩, ⟨.polynomial 32, [0, 49, 9, 6, 35], ⟨17, true, (13173/100000)⟩⟩]
def state6 : List Endpoint := [⟨17, true, (13173/100000)⟩, ⟨13, true, (22871/125000)⟩, ⟨356, true, (131781/1000000)⟩, ⟨346, true, (144363/1000000)⟩, ⟨236, true, (95153/1000000)⟩, ⟨569, true, (305601/1000000)⟩, ⟨148, true, (4857/15625)⟩, ⟨137, true, (15881/50000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 8, [57, 50, 7, 53, 36], ⟨157, true, (14799/125000)⟩⟩, ⟨.polynomial 11, [57, 62, 56, 64, 8, 63, 39], ⟨167, true, (66693/500000)⟩⟩, ⟨.polynomial 13, [4, 52, 48, 61, 57, 55, 21], ⟨357, true, (135767/1000000)⟩⟩, ⟨.polynomial 17, [71, 3, 53], ⟨14, true, (31773/100000)⟩⟩, ⟨.polynomial 18, [8, 66, 7], ⟨234, true, (83129/250000)⟩⟩, ⟨.polynomial 33, [9, 31, 60], ⟨237, true, (285269/1000000)⟩⟩, ⟨.polynomial 19, [41, 8, 62], ⟨156, false, (325857/500000)⟩⟩, ⟨.polynomial 20, [63, 62, 5], ⟨137, true, (159693/500000)⟩⟩]
def state7 : List Endpoint := [⟨137, true, (159693/500000)⟩, ⟨156, false, (325857/500000)⟩, ⟨237, true, (285269/1000000)⟩, ⟨234, true, (83129/250000)⟩, ⟨14, true, (31773/100000)⟩, ⟨357, true, (135767/1000000)⟩, ⟨167, true, (66693/500000)⟩, ⟨157, true, (14799/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 21, [7, 54, 6], ⟨156, true, (172389/500000)⟩⟩, ⟨.polynomial 22, [4], ⟨123, true, (83129/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [51, 64, 75, 79, 6, 69, 16], ⟨146, true, (376111/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [52, 65, 76, 80, 79, 24, 23], ⟨467, true, (117003/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [53, 66, 77, 81, 12, 4, 56], ⟨167, true, (137361/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [53, 63, 13, 81, 36, 75, 35], ⟨267, true, (104857/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [52, 17, 76, 18, 35, 25, 82], ⟨67, true, (129283/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [51, 4, 71, 18, 5, 78], ⟨126, true, (39911/200000)⟩⟩]
def state8 : List Endpoint := [⟨126, true, (39911/200000)⟩, ⟨67, true, (129283/1000000)⟩, ⟨267, true, (104857/1000000)⟩, ⟨167, true, (137361/1000000)⟩, ⟨467, true, (117003/1000000)⟩, ⟨146, true, (376111/1000000)⟩, ⟨123, true, (83129/250000)⟩, ⟨156, true, (172389/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨126, true, (39911/200000)⟩, ⟨67, true, (129283/1000000)⟩, ⟨267, true, (104857/1000000)⟩, ⟨167, true, (137361/1000000)⟩, ⟨467, true, (117003/1000000)⟩, ⟨123, true, (83129/250000)⟩, ⟨156, true, (172389/500000)⟩, ⟨137, true, (159693/500000)⟩, ⟨156, false, (325857/500000)⟩, ⟨237, true, (285269/1000000)⟩, ⟨14, true, (31773/100000)⟩, ⟨357, true, (135767/1000000)⟩, ⟨13, true, (22871/125000)⟩, ⟨356, true, (131781/1000000)⟩, ⟨346, true, (144363/1000000)⟩, ⟨569, true, (305601/1000000)⟩, ⟨148, true, (4857/15625)⟩, ⟨137, false, (72361/125000)⟩, ⟨347, true, (204607/1000000)⟩, ⟨26, true, (50821/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (139504837/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26799/50000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (549523019/3150050000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 17, 18, 19, 21, 22, 24, 29, 39, 44, 45, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 81, 82, 83, 84, 86, 87, 88, 89] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [23, 35, 7, 18, 55, 54, 53], ⟨27, true, (122679/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [24, 36, 8, 19, 13, 11], ⟨17, true, (135191/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [25, 37, 9, 20, 44, 40], ⟨157, true, (1483/12500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [25, 9, 44, 16, 26, 41], ⟨146, false, (638609/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [26, 1, 11, 15, 47, 41, 20], ⟨478, true, (15843/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [22, 8, 45, 46, 10, 14], ⟨236, true, (6203/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [23, 9, 46, 47, 48, 17], ⟨356, true, (16663/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [24, 10, 47, 48, 50, 23, 2], ⟨468, true, (66709/500000)⟩⟩]
def state9 : List Endpoint := [⟨468, true, (66709/500000)⟩, ⟨356, true, (16663/125000)⟩, ⟨236, true, (6203/62500)⟩, ⟨478, true, (15843/125000)⟩, ⟨146, false, (638609/1000000)⟩, ⟨157, true, (1483/12500)⟩, ⟨17, true, (135191/1000000)⟩, ⟨27, true, (122679/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 11, 12, 43, 44, 41, 23], ⟨579, true, (3099/25000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [17, 12, 41, 6, 54, 53, 23], ⟨347, true, (26089/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [18, 13, 42, 7, 47, 26, 2], ⟨478, true, (32861/250000)⟩⟩, ⟨.polynomial 26, [62, 9, 46], ⟨14, true, (321191/1000000)⟩⟩, ⟨.polynomial 27, [6, 14, 52], ⟨237, true, (59421/200000)⟩⟩, ⟨.polynomial 1, [36, 3, 48], ⟨137, false, (574783/1000000)⟩⟩, ⟨.polynomial 28, [55, 54, 17], ⟨137, true, (323361/1000000)⟩⟩, ⟨.polynomial 29, [50, 4, 46], ⟨148, true, (79361/250000)⟩⟩]
def state10 : List Endpoint := [⟨148, true, (79361/250000)⟩, ⟨137, true, (323361/1000000)⟩, ⟨137, false, (574783/1000000)⟩, ⟨237, true, (59421/200000)⟩, ⟨14, true, (321191/1000000)⟩, ⟨478, true, (32861/250000)⟩, ⟨347, true, (26089/125000)⟩, ⟨579, true, (3099/25000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 30, [48, 7, 46], ⟨569, true, (7749/25000)⟩⟩, ⟨.polynomial 34, [69, 58, 29, 10, 39], ⟨36, true, (101463/1000000)⟩⟩, ⟨.polynomial 31, [23, 58, 5, 59, 4], ⟨236, true, (6367/62500)⟩⟩, ⟨.polynomial 5, [63, 59, 9, 60, 5], ⟨346, true, (73029/500000)⟩⟩, ⟨.polynomial 6, [62, 60, 31, 61, 6], ⟨356, true, (8391/62500)⟩⟩, ⟨.polynomial 7, [74, 65, 9, 26, 45], ⟨13, true, (97743/500000)⟩⟩, ⟨.polynomial 32, [0, 57, 10, 7, 45], ⟨17, true, (139237/1000000)⟩⟩, ⟨.polynomial 8, [65, 58, 8, 61, 46], ⟨157, true, (119201/1000000)⟩⟩]
def state11 : List Endpoint := [⟨157, true, (119201/1000000)⟩, ⟨17, true, (139237/1000000)⟩, ⟨13, true, (97743/500000)⟩, ⟨356, true, (8391/62500)⟩, ⟨346, true, (73029/500000)⟩, ⟨236, true, (6367/62500)⟩, ⟨36, true, (101463/1000000)⟩, ⟨569, true, (7749/25000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 13, [3, 59, 56, 68, 64, 62, 20], ⟨357, true, (34651/250000)⟩⟩, ⟨.polynomial 35, [7, 26, 65], ⟨37, true, (161873/500000)⟩⟩, ⟨.polynomial 17, [77, 3, 61], ⟨14, true, (325237/1000000)⟩⟩, ⟨.polynomial 18, [8, 73, 7], ⟨234, true, (34093/100000)⟩⟩, ⟨.polynomial 33, [9, 30, 68], ⟨237, true, (299729/1000000)⟩⟩, ⟨.polynomial 19, [51, 8, 70], ⟨156, false, (649239/1000000)⟩⟩, ⟨.polynomial 21, [6, 62, 33], ⟨156, true, (174781/500000)⟩⟩, ⟨.polynomial 22, [3], ⟨123, true, (34093/100000)⟩⟩]
def state12 : List Endpoint := [⟨123, true, (34093/100000)⟩, ⟨156, true, (174781/500000)⟩, ⟨156, false, (649239/1000000)⟩, ⟨237, true, (299729/1000000)⟩, ⟨234, true, (34093/100000)⟩, ⟨14, true, (325237/1000000)⟩, ⟨37, true, (161873/500000)⟩, ⟨357, true, (34651/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [60, 71, 80, 14, 5, 76, 16], ⟨146, true, (95439/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [61, 72, 81, 15, 84, 23, 22], ⟨467, true, (119379/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [62, 73, 82, 16, 11, 19, 65], ⟨167, true, (69641/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [62, 70, 12, 86, 54, 81, 35], ⟨267, true, (107227/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [61, 16, 82, 17, 35, 10, 87], ⟨67, true, (66041/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [60, 4, 78, 17, 5, 84], ⟨126, true, (205361/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [61, 73, 23, 28, 93, 92, 91], ⟨27, true, (15381/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [62, 74, 24, 29, 17, 12], ⟨17, true, (14073/100000)⟩⟩]
def state13 : List Endpoint := [⟨17, true, (14073/100000)⟩, ⟨27, true, (15381/125000)⟩, ⟨126, true, (205361/1000000)⟩, ⟨67, true, (66041/500000)⟩, ⟨267, true, (107227/1000000)⟩, ⟨167, true, (69641/500000)⟩, ⟨467, true, (119379/1000000)⟩, ⟨146, true, (95439/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨17, true, (14073/100000)⟩, ⟨27, true, (15381/125000)⟩, ⟨126, true, (205361/1000000)⟩, ⟨67, true, (66041/500000)⟩, ⟨267, true, (107227/1000000)⟩, ⟨167, true, (69641/500000)⟩, ⟨467, true, (119379/1000000)⟩, ⟨123, true, (34093/100000)⟩, ⟨156, true, (174781/500000)⟩, ⟨156, false, (649239/1000000)⟩, ⟨237, true, (299729/1000000)⟩, ⟨357, true, (34651/250000)⟩, ⟨157, true, (119201/1000000)⟩, ⟨13, true, (97743/500000)⟩, ⟨356, true, (8391/62500)⟩, ⟨346, true, (73029/500000)⟩, ⟨569, true, (7749/25000)⟩, ⟨148, true, (79361/250000)⟩, ⟨137, false, (574783/1000000)⟩, ⟨478, true, (32861/250000)⟩, ⟨26, true, (50821/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (139504837/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26799/50000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (549523019/3150050000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 15, 16, 18, 19, 20, 23, 24, 26, 29, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [23, 8, 42, 14, 24, 39], ⟨146, false, (318067/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [19, 6, 42, 43, 8, 11], ⟨236, true, (51829/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [20, 7, 43, 44, 45, 13], ⟨356, true, (26943/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [21, 8, 44, 45, 47, 20, 22], ⟨468, true, (27107/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 9, 10, 40, 41, 38, 20], ⟨579, true, (62359/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [14, 10, 38, 17, 51, 50, 20], ⟨347, true, (104683/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [15, 11, 39, 18, 44, 23, 2], ⟨478, true, (132959/1000000)⟩⟩, ⟨.polynomial 26, [59, 7, 43], ⟨14, true, (32673/100000)⟩⟩]
def state14 : List Endpoint := [⟨14, true, (32673/100000)⟩, ⟨478, true, (132959/1000000)⟩, ⟨347, true, (104683/500000)⟩, ⟨579, true, (62359/500000)⟩, ⟨468, true, (27107/200000)⟩, ⟨356, true, (26943/200000)⟩, ⟨236, true, (51829/500000)⟩, ⟨146, false, (318067/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 27, [6, 12, 49], ⟨237, true, (60777/200000)⟩⟩, ⟨.polynomial 1, [33, 3, 45], ⟨137, false, (574129/1000000)⟩⟩, ⟨.polynomial 28, [52, 51, 15], ⟨137, true, (162641/500000)⟩⟩, ⟨.polynomial 29, [47, 4, 43], ⟨148, true, (318959/1000000)⟩⟩, ⟨.polynomial 30, [45, 7, 43], ⟨569, true, (155359/500000)⟩⟩, ⟨.polynomial 34, [66, 55, 26, 10, 36], ⟨36, true, (51841/500000)⟩⟩, ⟨.polynomial 31, [21, 55, 5, 56, 4], ⟨236, true, (2089/20000)⟩⟩, ⟨.polynomial 5, [60, 56, 9, 57, 5], ⟨346, true, (146331/1000000)⟩⟩]
def state15 : List Endpoint := [⟨346, true, (146331/1000000)⟩, ⟨236, true, (2089/20000)⟩, ⟨36, true, (51841/500000)⟩, ⟨569, true, (155359/500000)⟩, ⟨148, true, (318959/1000000)⟩, ⟨137, true, (162641/500000)⟩, ⟨137, false, (574129/1000000)⟩, ⟨237, true, (60777/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 6, [59, 57, 27, 58, 6], ⟨356, true, (33717/250000)⟩⟩, ⟨.polynomial 7, [71, 62, 9, 24, 42], ⟨13, true, (50181/250000)⟩⟩, ⟨.polynomial 32, [0, 54, 10, 7, 42], ⟨17, true, (17819/125000)⟩⟩, ⟨.polynomial 8, [62, 55, 8, 58, 43], ⟨157, true, (119471/1000000)⟩⟩, ⟨.polynomial 13, [3, 56, 53, 65, 61, 59, 19], ⟨357, true, (4351/31250)⟩⟩, ⟨.polynomial 35, [7, 24, 62], ⟨37, true, (82191/250000)⟩⟩, ⟨.polynomial 17, [74, 3, 58], ⟨14, true, (41069/125000)⟩⟩, ⟨.polynomial 18, [8, 70, 7], ⟨234, true, (343781/1000000)⟩⟩]
def state16 : List Endpoint := [⟨234, true, (343781/1000000)⟩, ⟨14, true, (41069/125000)⟩, ⟨37, true, (82191/250000)⟩, ⟨357, true, (4351/31250)⟩, ⟨157, true, (119471/1000000)⟩, ⟨17, true, (17819/125000)⟩, ⟨13, true, (50181/250000)⟩, ⟨356, true, (33717/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 33, [9, 28, 65], ⟨237, true, (304677/1000000)⟩⟩, ⟨.polynomial 19, [48, 8, 67], ⟨156, false, (648627/1000000)⟩⟩, ⟨.polynomial 21, [6, 59, 31], ⟨156, true, (351753/1000000)⟩⟩, ⟨.polynomial 22, [3], ⟨123, true, (343781/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [57, 68, 77, 14, 5, 73, 16], ⟨146, true, (191659/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [58, 69, 78, 15, 81, 23, 22], ⟨467, true, (4797/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [59, 70, 79, 16, 11, 19, 62], ⟨167, true, (70079/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [59, 67, 12, 83, 51, 78, 33], ⟨267, true, (13493/125000)⟩⟩]
def state17 : List Endpoint := [⟨267, true, (13493/125000)⟩, ⟨167, true, (70079/500000)⟩, ⟨467, true, (4797/40000)⟩, ⟨146, true, (191659/500000)⟩, ⟨123, true, (343781/1000000)⟩, ⟨156, true, (351753/1000000)⟩, ⟨156, false, (648627/1000000)⟩, ⟨237, true, (304677/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [58, 16, 79, 17, 33, 10, 84], ⟨67, true, (132883/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [57, 4, 75, 17, 5, 81], ⟨126, true, (41443/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [58, 70, 23, 28, 90, 89, 88], ⟨27, true, (123227/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [59, 71, 24, 29, 17, 12], ⟨17, true, (143229/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [59, 9, 78, 19, 60, 75], ⟨146, false, (317761/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [27, 6, 78, 79, 9, 12], ⟨236, true, (1313/12500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [28, 7, 79, 80, 81, 17], ⟨356, true, (13497/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [29, 8, 80, 81, 83, 27, 32], ⟨468, true, (68037/500000)⟩⟩]
def state18 : List Endpoint := [⟨468, true, (68037/500000)⟩, ⟨356, true, (13497/100000)⟩, ⟨236, true, (1313/12500)⟩, ⟨146, false, (317761/500000)⟩, ⟨17, true, (143229/1000000)⟩, ⟨27, true, (123227/1000000)⟩, ⟨126, true, (41443/200000)⟩, ⟨67, true, (132883/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨468, true, (68037/500000)⟩, ⟨356, true, (13497/100000)⟩, ⟨236, true, (1313/12500)⟩, ⟨146, false, (317761/500000)⟩, ⟨17, true, (143229/1000000)⟩, ⟨27, true, (123227/1000000)⟩, ⟨126, true, (41443/200000)⟩, ⟨67, true, (132883/1000000)⟩, ⟨267, true, (13493/125000)⟩, ⟨167, true, (70079/500000)⟩, ⟨467, true, (4797/40000)⟩, ⟨123, true, (343781/1000000)⟩, ⟨156, false, (648627/1000000)⟩, ⟨357, true, (4351/31250)⟩, ⟨157, true, (119471/1000000)⟩, ⟨13, true, (50181/250000)⟩, ⟨346, true, (146331/1000000)⟩, ⟨569, true, (155359/500000)⟩, ⟨148, true, (318959/1000000)⟩, ⟨26, true, (50821/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (139504837/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26799/50000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (549523019/3150050000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 19, 20, 22, 24, 27, 28, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 9, 10, 35, 36, 33, 17], ⟨579, true, (6243/50000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [13, 10, 33, 15, 46, 45, 17], ⟨347, true, (209507/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [14, 11, 34, 16, 39, 20, 2], ⟨478, true, (133331/1000000)⟩⟩, ⟨.polynomial 26, [54, 7, 38], ⟨14, true, (329229/1000000)⟩⟩, ⟨.polynomial 27, [6, 12, 44], ⟨237, true, (4781/15625)⟩⟩, ⟨.polynomial 1, [28, 3, 40], ⟨137, false, (143497/250000)⟩⟩, ⟨.polynomial 28, [47, 46, 15], ⟨137, true, (163079/500000)⟩⟩, ⟨.polynomial 29, [42, 4, 38], ⟨148, true, (319331/1000000)⟩⟩]
def state19 : List Endpoint := [⟨148, true, (319331/1000000)⟩, ⟨137, true, (163079/500000)⟩, ⟨137, false, (143497/250000)⟩, ⟨237, true, (4781/15625)⟩, ⟨14, true, (329229/1000000)⟩, ⟨478, true, (133331/1000000)⟩, ⟨347, true, (209507/1000000)⟩, ⟨579, true, (6243/50000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 30, [40, 7, 38], ⟨569, true, (15543/50000)⟩⟩, ⟨.polynomial 34, [61, 50, 24, 10, 31], ⟨36, true, (20909/200000)⟩⟩, ⟨.polynomial 31, [21, 50, 5, 51, 4], ⟨236, true, (105277/1000000)⟩⟩, ⟨.polynomial 5, [55, 51, 9, 52, 5], ⟨346, true, (14639/100000)⟩⟩, ⟨.polynomial 6, [54, 52, 25, 53, 6], ⟨356, true, (135003/1000000)⟩⟩, ⟨.polynomial 7, [66, 57, 9, 24, 37], ⟨13, true, (202767/1000000)⟩⟩, ⟨.polynomial 32, [0, 49, 10, 7, 37], ⟨17, true, (72013/500000)⟩⟩, ⟨.polynomial 8, [57, 50, 8, 53, 38], ⟨157, true, (23919/200000)⟩⟩]
def state20 : List Endpoint := [⟨157, true, (23919/200000)⟩, ⟨17, true, (72013/500000)⟩, ⟨13, true, (202767/1000000)⟩, ⟨356, true, (135003/1000000)⟩, ⟨346, true, (14639/100000)⟩, ⟨236, true, (105277/1000000)⟩, ⟨36, true, (20909/200000)⟩, ⟨569, true, (15543/50000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 13, [3, 51, 48, 60, 56, 54, 19], ⟨357, true, (69693/500000)⟩⟩, ⟨.polynomial 35, [7, 24, 57], ⟨37, true, (82607/250000)⟩⟩, ⟨.polynomial 17, [69, 3, 53], ⟨14, true, (165013/500000)⟩⟩, ⟨.polynomial 18, [8, 65, 7], ⟨234, true, (344667/1000000)⟩⟩, ⟨.polynomial 33, [9, 28, 60], ⟨237, true, (306221/1000000)⟩⟩, ⟨.polynomial 19, [43, 8, 62], ⟨156, false, (162123/250000)⟩⟩, ⟨.polynomial 21, [6, 54, 31], ⟨156, true, (352753/1000000)⟩⟩, ⟨.polynomial 22, [3], ⟨123, true, (344667/1000000)⟩⟩]
def state21 : List Endpoint := [⟨123, true, (344667/1000000)⟩, ⟨156, true, (352753/1000000)⟩, ⟨156, false, (162123/250000)⟩, ⟨237, true, (306221/1000000)⟩, ⟨234, true, (344667/1000000)⟩, ⟨14, true, (165013/500000)⟩, ⟨37, true, (82607/250000)⟩, ⟨357, true, (69693/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [52, 63, 72, 14, 5, 68, 16], ⟨146, true, (383813/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [53, 64, 73, 15, 76, 23, 22], ⟨467, true, (120081/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [54, 65, 74, 16, 11, 19, 57], ⟨167, true, (140551/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [54, 62, 12, 78, 46, 73, 33], ⟨267, true, (108173/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [53, 16, 74, 17, 33, 10, 79], ⟨67, true, (3329/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [52, 4, 70, 17, 5, 76], ⟨126, true, (103899/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [53, 65, 23, 28, 85, 84, 83], ⟨27, true, (30827/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [54, 66, 24, 29, 17, 12], ⟨17, true, (72161/500000)⟩⟩]
def state22 : List Endpoint := [⟨17, true, (72161/500000)⟩, ⟨27, true, (30827/250000)⟩, ⟨126, true, (103899/500000)⟩, ⟨67, true, (3329/25000)⟩, ⟨267, true, (108173/1000000)⟩, ⟨167, true, (140551/1000000)⟩, ⟨467, true, (120081/1000000)⟩, ⟨146, true, (383813/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [54, 9, 73, 19, 55, 70], ⟨146, false, (635387/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [27, 6, 73, 74, 9, 12], ⟨236, true, (105459/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [28, 7, 74, 75, 76, 17], ⟨356, true, (33757/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [29, 8, 75, 76, 78, 27, 32], ⟨468, true, (27241/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 9, 10, 71, 72, 69, 27], ⟨579, true, (124887/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [15, 10, 69, 21, 82, 81, 25], ⟨347, true, (10477/50000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [16, 11, 70, 22, 75, 30, 2], ⟨478, true, (5337/40000)⟩⟩, ⟨.polynomial 26, [90, 7, 74], ⟨14, true, (165161/500000)⟩⟩]
def state23 : List Endpoint := [⟨14, true, (165161/500000)⟩, ⟨478, true, (5337/40000)⟩, ⟨347, true, (10477/50000)⟩, ⟨579, true, (124887/1000000)⟩, ⟨468, true, (27241/200000)⟩, ⟨356, true, (33757/250000)⟩, ⟨236, true, (105459/1000000)⟩, ⟨146, false, (635387/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨14, true, (165161/500000)⟩, ⟨478, true, (5337/40000)⟩, ⟨347, true, (10477/50000)⟩, ⟨579, true, (124887/1000000)⟩, ⟨356, true, (33757/250000)⟩, ⟨236, true, (105459/1000000)⟩, ⟨146, false, (635387/1000000)⟩, ⟨27, true, (30827/250000)⟩, ⟨126, true, (103899/500000)⟩, ⟨67, true, (3329/25000)⟩, ⟨267, true, (108173/1000000)⟩, ⟨167, true, (140551/1000000)⟩, ⟨123, true, (344667/1000000)⟩, ⟨357, true, (69693/500000)⟩, ⟨13, true, (202767/1000000)⟩, ⟨26, true, (50821/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (139504837/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26799/50000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (549523019/3150050000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 16, 23, 26, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 27, [5, 10, 36], ⟨237, true, (38329/125000)⟩⟩, ⟨.polynomial 1, [20, 3, 32], ⟨137, false, (114791/200000)⟩⟩, ⟨.polynomial 28, [39, 38, 13], ⟨137, true, (326551/1000000)⟩⟩, ⟨.polynomial 29, [34, 4, 30], ⟨148, true, (12777/40000)⟩⟩, ⟨.polynomial 30, [32, 7, 30], ⟨569, true, (310887/1000000)⟩⟩, ⟨.polynomial 34, [53, 42, 19, 9, 23], ⟨36, true, (104873/1000000)⟩⟩, ⟨.polynomial 31, [18, 42, 5, 43, 4], ⟨236, true, (26383/250000)⟩⟩, ⟨.polynomial 5, [47, 43, 9, 44, 5], ⟨346, true, (146403/1000000)⟩⟩]
def state24 : List Endpoint := [⟨346, true, (146403/1000000)⟩, ⟨236, true, (26383/250000)⟩, ⟨36, true, (104873/1000000)⟩, ⟨569, true, (310887/1000000)⟩, ⟨148, true, (12777/40000)⟩, ⟨137, true, (326551/1000000)⟩, ⟨137, false, (114791/200000)⟩, ⟨237, true, (38329/125000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 6, [46, 44, 21, 45, 6], ⟨356, true, (33759/250000)⟩⟩, ⟨.polynomial 7, [58, 49, 9, 21, 29], ⟨13, true, (20353/100000)⟩⟩, ⟨.polynomial 32, [0, 41, 10, 7, 29], ⟨17, true, (144661/1000000)⟩⟩, ⟨.polynomial 8, [49, 42, 8, 45, 30], ⟨157, true, (2393/20000)⟩⟩, ⟨.polynomial 13, [3, 43, 40, 52, 48, 46, 18], ⟨357, true, (139421/1000000)⟩⟩, ⟨.polynomial 35, [7, 22, 49], ⟨37, true, (331033/1000000)⟩⟩, ⟨.polynomial 17, [61, 3, 45], ⟨14, true, (330661/1000000)⟩⟩, ⟨.polynomial 18, [8, 57, 7], ⟨234, true, (68987/200000)⟩⟩]
def state25 : List Endpoint := [⟨234, true, (68987/200000)⟩, ⟨14, true, (330661/1000000)⟩, ⟨37, true, (331033/1000000)⟩, ⟨357, true, (139421/1000000)⟩, ⟨157, true, (2393/20000)⟩, ⟨17, true, (144661/1000000)⟩, ⟨13, true, (20353/100000)⟩, ⟨356, true, (33759/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 33, [9, 26, 52], ⟨237, true, (61341/200000)⟩⟩, ⟨.polynomial 19, [35, 8, 54], ⟨156, false, (648459/1000000)⟩⟩, ⟨.polynomial 21, [6, 46, 29], ⟨156, true, (353201/1000000)⟩⟩, ⟨.polynomial 22, [3], ⟨123, true, (68987/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [44, 55, 64, 14, 5, 60, 16], ⟨146, true, (383981/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [45, 56, 65, 15, 68, 23, 22], ⟨467, true, (1877/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [46, 57, 66, 16, 11, 19, 49], ⟨167, true, (140723/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [46, 54, 12, 70, 38, 65, 31], ⟨267, true, (21649/200000)⟩⟩]
def state26 : List Endpoint := [⟨267, true, (21649/200000)⟩, ⟨167, true, (140723/1000000)⟩, ⟨467, true, (1877/15625)⟩, ⟨146, true, (383981/1000000)⟩, ⟨123, true, (68987/200000)⟩, ⟨156, true, (353201/1000000)⟩, ⟨156, false, (648459/1000000)⟩, ⟨237, true, (61341/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [45, 16, 66, 17, 31, 10, 71], ⟨67, true, (8329/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [44, 4, 62, 17, 5, 68], ⟨126, true, (207981/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [45, 57, 23, 28, 77, 76, 75], ⟨27, true, (24669/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [46, 58, 24, 29, 17, 12], ⟨17, true, (36197/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [46, 9, 65, 19, 47, 62], ⟨146, false, (317677/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [27, 6, 65, 66, 9, 12], ⟨236, true, (105587/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [28, 7, 66, 67, 68, 17], ⟨356, true, (67521/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [29, 8, 67, 68, 70, 27, 32], ⟨468, true, (68119/500000)⟩⟩]
def state27 : List Endpoint := [⟨468, true, (68119/500000)⟩, ⟨356, true, (67521/500000)⟩, ⟨236, true, (105587/1000000)⟩, ⟨146, false, (317677/500000)⟩, ⟨17, true, (36197/250000)⟩, ⟨27, true, (24669/200000)⟩, ⟨126, true, (207981/1000000)⟩, ⟨67, true, (8329/62500)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 9, 10, 63, 64, 61, 27], ⟨579, true, (124893/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [15, 10, 61, 21, 74, 73, 25], ⟨347, true, (209549/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [16, 11, 62, 22, 67, 30, 2], ⟨478, true, (133451/1000000)⟩⟩, ⟨.polynomial 26, [82, 7, 66], ⟨14, true, (82697/250000)⟩⟩, ⟨.polynomial 27, [6, 12, 72], ⟨237, true, (19177/62500)⟩⟩, ⟨.polynomial 1, [56, 3, 68], ⟨137, false, (286973/500000)⟩⟩, ⟨.polynomial 28, [75, 74, 15], ⟨137, true, (326723/1000000)⟩⟩, ⟨.polynomial 29, [70, 4, 66], ⟨148, true, (319451/1000000)⟩⟩]
def state28 : List Endpoint := [⟨148, true, (319451/1000000)⟩, ⟨137, true, (326723/1000000)⟩, ⟨137, false, (286973/500000)⟩, ⟨237, true, (19177/62500)⟩, ⟨14, true, (82697/250000)⟩, ⟨478, true, (133451/1000000)⟩, ⟨347, true, (209549/1000000)⟩, ⟨579, true, (124893/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨148, true, (319451/1000000)⟩, ⟨137, true, (326723/1000000)⟩, ⟨137, false, (286973/500000)⟩, ⟨237, true, (19177/62500)⟩, ⟨14, true, (82697/250000)⟩, ⟨478, true, (133451/1000000)⟩, ⟨347, true, (209549/1000000)⟩, ⟨579, true, (124893/1000000)⟩, ⟨356, true, (67521/500000)⟩, ⟨146, false, (317677/500000)⟩, ⟨27, true, (24669/200000)⟩, ⟨126, true, (207981/1000000)⟩, ⟨67, true, (8329/62500)⟩, ⟨267, true, (21649/200000)⟩, ⟨167, true, (140723/1000000)⟩, ⟨123, true, (68987/200000)⟩, ⟨357, true, (139421/1000000)⟩, ⟨13, true, (20353/100000)⟩, ⟨26, true, (50821/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (139504837/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26799/50000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (549523019/3150050000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 15, 16, 17, 20, 27, 30, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 30, [31, 7, 29], ⟨569, true, (310893/1000000)⟩⟩, ⟨.polynomial 34, [52, 41, 18, 9, 22], ⟨36, true, (52497/500000)⟩⟩, ⟨.polynomial 31, [17, 41, 5, 42, 4], ⟨236, true, (105609/1000000)⟩⟩, ⟨.polynomial 5, [46, 42, 9, 43, 5], ⟨346, true, (146407/1000000)⟩⟩, ⟨.polynomial 6, [45, 43, 20, 44, 6], ⟨356, true, (33761/250000)⟩⟩, ⟨.polynomial 7, [57, 48, 9, 20, 28], ⟨13, true, (101907/500000)⟩⟩, ⟨.polynomial 32, [0, 40, 10, 7, 28], ⟨17, true, (14493/100000)⟩⟩, ⟨.polynomial 8, [48, 41, 8, 44, 29], ⟨157, true, (59837/500000)⟩⟩]
def state29 : List Endpoint := [⟨157, true, (59837/500000)⟩, ⟨17, true, (14493/100000)⟩, ⟨13, true, (101907/500000)⟩, ⟨356, true, (33761/250000)⟩, ⟨346, true, (146407/1000000)⟩, ⟨236, true, (105609/1000000)⟩, ⟨36, true, (52497/500000)⟩, ⟨569, true, (310893/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 13, [3, 42, 39, 51, 47, 45, 17], ⟨357, true, (139429/1000000)⟩⟩, ⟨.polynomial 35, [7, 21, 48], ⟨37, true, (165629/500000)⟩⟩, ⟨.polynomial 17, [60, 3, 44], ⟨14, true, (33093/100000)⟩⟩, ⟨.polynomial 18, [8, 56, 7], ⟨234, true, (43127/125000)⟩⟩, ⟨.polynomial 33, [9, 25, 51], ⟨237, true, (153427/500000)⟩⟩, ⟨.polynomial 19, [34, 8, 53], ⟨156, false, (648451/1000000)⟩⟩, ⟨.polynomial 21, [6, 45, 28], ⟨156, true, (353397/1000000)⟩⟩, ⟨.polynomial 22, [3], ⟨123, true, (43127/125000)⟩⟩]
def state30 : List Endpoint := [⟨123, true, (43127/125000)⟩, ⟨156, true, (353397/1000000)⟩, ⟨156, false, (648451/1000000)⟩, ⟨237, true, (153427/500000)⟩, ⟨234, true, (43127/125000)⟩, ⟨14, true, (33093/100000)⟩, ⟨37, true, (165629/500000)⟩, ⟨357, true, (139429/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [43, 54, 63, 14, 5, 59, 16], ⟨146, true, (96011/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [44, 55, 64, 15, 67, 23, 22], ⟨467, true, (120143/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [45, 56, 65, 16, 11, 19, 48], ⟨167, true, (140797/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [45, 53, 12, 69, 37, 64, 30], ⟨267, true, (27067/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [44, 16, 65, 17, 30, 10, 70], ⟨67, true, (16663/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [43, 4, 61, 17, 5, 67], ⟨126, true, (208041/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [44, 56, 23, 28, 76, 75, 74], ⟨27, true, (123361/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [45, 57, 24, 29, 17, 12], ⟨17, true, (144983/1000000)⟩⟩]
def state31 : List Endpoint := [⟨17, true, (144983/1000000)⟩, ⟨27, true, (123361/1000000)⟩, ⟨126, true, (208041/1000000)⟩, ⟨67, true, (16663/125000)⟩, ⟨267, true, (27067/250000)⟩, ⟨167, true, (140797/1000000)⟩, ⟨467, true, (120143/1000000)⟩, ⟨146, true, (96011/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [45, 9, 64, 19, 46, 61], ⟨146, false, (317673/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [27, 6, 64, 65, 9, 12], ⟨236, true, (52813/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [28, 7, 65, 66, 67, 17], ⟨356, true, (27009/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [29, 8, 66, 67, 69, 27, 32], ⟨468, true, (136247/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 9, 10, 62, 63, 60, 27], ⟨579, true, (62447/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [15, 10, 60, 21, 73, 72, 25], ⟨347, true, (209551/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [16, 11, 61, 22, 66, 30, 2], ⟨478, true, (66729/500000)⟩⟩, ⟨.polynomial 26, [81, 7, 65], ⟨14, true, (330983/1000000)⟩⟩]
def state32 : List Endpoint := [⟨14, true, (330983/1000000)⟩, ⟨478, true, (66729/500000)⟩, ⟨347, true, (209551/1000000)⟩, ⟨579, true, (62447/500000)⟩, ⟨468, true, (136247/1000000)⟩, ⟨356, true, (27009/200000)⟩, ⟨236, true, (52813/500000)⟩, ⟨146, false, (317673/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨14, true, (330983/1000000)⟩, ⟨478, true, (66729/500000)⟩, ⟨347, true, (209551/1000000)⟩, ⟨579, true, (62447/500000)⟩, ⟨356, true, (27009/200000)⟩, ⟨236, true, (52813/500000)⟩, ⟨27, true, (123361/1000000)⟩, ⟨126, true, (208041/1000000)⟩, ⟨67, true, (16663/125000)⟩, ⟨267, true, (27067/250000)⟩, ⟨167, true, (140797/1000000)⟩, ⟨123, true, (43127/125000)⟩, ⟨357, true, (139429/1000000)⟩, ⟨13, true, (101907/500000)⟩, ⟨26, true, (50821/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (139504837/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26799/50000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 5, 6, 9, 10, 11, 12, 13, 16, 23, 26, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 27, [5, 9, 34], ⟨237, true, (153447/500000)⟩⟩, ⟨.polynomial 1, [19, 3, 31], ⟨137, false, (71743/125000)⟩⟩, ⟨.polynomial 28, [37, 36, 12], ⟨137, true, (326797/1000000)⟩⟩, ⟨.polynomial 29, [33, 4, 29], ⟨148, true, (159729/500000)⟩⟩, ⟨.polynomial 30, [31, 7, 29], ⟨569, true, (155447/500000)⟩⟩, ⟨.polynomial 34, [51, 40, 18, 9, 22], ⟨36, true, (105039/1000000)⟩⟩, ⟨.polynomial 31, [17, 40, 5, 41, 4], ⟨236, true, (105633/1000000)⟩⟩, ⟨.polynomial 5, [45, 41, 9, 42, 5], ⟨346, true, (18301/125000)⟩⟩]
def state33 : List Endpoint := [⟨346, true, (18301/125000)⟩, ⟨236, true, (105633/1000000)⟩, ⟨36, true, (105039/1000000)⟩, ⟨569, true, (155447/500000)⟩, ⟨148, true, (159729/500000)⟩, ⟨137, true, (326797/1000000)⟩, ⟨137, false, (71743/125000)⟩, ⟨237, true, (153447/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 6, [44, 42, 20, 43, 6], ⟨356, true, (67523/500000)⟩⟩, ⟨.polynomial 7, [56, 47, 9, 20, 28], ⟨13, true, (101961/500000)⟩⟩, ⟨.polynomial 32, [0, 40, 10, 7, 28], ⟨17, true, (72521/500000)⟩⟩, ⟨.polynomial 8, [47, 41, 8, 43, 29], ⟨157, true, (23937/200000)⟩⟩, ⟨.polynomial 35, [6, 20, 46], ⟨37, true, (331343/1000000)⟩⟩, ⟨.polynomial 17, [58, 2, 43], ⟨14, true, (165521/500000)⟩⟩, ⟨.polynomial 18, [7, 54, 6], ⟨234, true, (345041/1000000)⟩⟩, ⟨.polynomial 33, [8, 24, 49], ⟨237, true, (306901/1000000)⟩⟩]
def state34 : List Endpoint := [⟨237, true, (306901/1000000)⟩, ⟨234, true, (345041/1000000)⟩, ⟨14, true, (165521/500000)⟩, ⟨37, true, (331343/1000000)⟩, ⟨157, true, (23937/200000)⟩, ⟨17, true, (72521/500000)⟩, ⟨13, true, (101961/500000)⟩, ⟨356, true, (67523/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 19, [33, 7, 51], ⟨156, false, (648449/1000000)⟩⟩, ⟨.polynomial 21, [5, 44, 27], ⟨156, true, (176741/500000)⟩⟩, ⟨.polynomial 22, [3], ⟨123, true, (345041/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [42, 52, 61, 13, 5, 57, 15], ⟨146, true, (384067/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [43, 53, 62, 14, 9, 17, 46], ⟨167, true, (35207/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [43, 51, 10, 66, 35, 61, 28], ⟨267, true, (4331/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [42, 14, 62, 15, 28, 9, 67], ⟨67, true, (3333/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [41, 3, 58, 15, 4, 64], ⟨126, true, (208061/1000000)⟩⟩]
def state35 : List Endpoint := [⟨126, true, (208061/1000000)⟩, ⟨67, true, (3333/25000)⟩, ⟨267, true, (4331/40000)⟩, ⟨167, true, (35207/250000)⟩, ⟨146, true, (384067/1000000)⟩, ⟨123, true, (345041/1000000)⟩, ⟨156, true, (176741/500000)⟩, ⟨156, false, (648449/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [42, 54, 21, 26, 14, 10], ⟨17, true, (18133/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [42, 7, 60, 16, 71, 15], ⟨36, true, (21011/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [43, 8, 61, 17, 44, 58], ⟨146, false, (39709/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [25, 6, 61, 62, 8, 11], ⟨236, true, (52819/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [26, 7, 62, 63, 65, 24, 29], ⟨468, true, (109/800)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [12, 8, 56, 17, 68, 67, 21], ⟨347, true, (13097/62500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [13, 9, 57, 18, 61, 26, 1], ⟨478, true, (133461/1000000)⟩⟩, ⟨.polynomial 25, [5, 8, 65], ⟨37, true, (2651/8000)⟩⟩]
def state36 : List Endpoint := [⟨37, true, (2651/8000)⟩, ⟨478, true, (133461/1000000)⟩, ⟨347, true, (13097/62500)⟩, ⟨468, true, (109/800)⟩, ⟨236, true, (52819/500000)⟩, ⟨146, false, (39709/62500)⟩, ⟨36, true, (21011/200000)⟩, ⟨17, true, (18133/125000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨37, true, (2651/8000)⟩, ⟨478, true, (133461/1000000)⟩, ⟨347, true, (13097/62500)⟩, ⟨236, true, (52819/500000)⟩, ⟨146, false, (39709/62500)⟩, ⟨36, true, (21011/200000)⟩, ⟨17, true, (18133/125000)⟩, ⟨126, true, (208061/1000000)⟩, ⟨267, true, (4331/40000)⟩, ⟨167, true, (35207/250000)⟩, ⟨123, true, (345041/1000000)⟩, ⟨356, true, (67523/500000)⟩, ⟨346, true, (18301/125000)⟩, ⟨569, true, (155447/500000)⟩, ⟨26, true, (50821/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (139504837/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26799/50000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 13, 23, 24, 27, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 26, [42, 6, 29], ⟨14, true, (41383/125000)⟩⟩, ⟨.polynomial 27, [4, 9, 33], ⟨237, true, (306913/1000000)⟩⟩, ⟨.polynomial 1, [20, 4, 31], ⟨137, false, (573943/1000000)⟩⟩, ⟨.polynomial 28, [36, 35, 12], ⟨137, true, (81707/250000)⟩⟩, ⟨.polynomial 29, [33, 5, 29], ⟨148, true, (319461/1000000)⟩⟩, ⟨.polynomial 31, [15, 37, 3, 38, 2], ⟨236, true, (2641/25000)⟩⟩, ⟨.polynomial 7, [50, 42, 5, 16, 25], ⟨13, true, (203963/1000000)⟩⟩, ⟨.polynomial 32, [0, 36, 6, 3, 25], ⟨17, true, (2267/15625)⟩⟩]
def state37 : List Endpoint := [⟨17, true, (2267/15625)⟩, ⟨13, true, (203963/1000000)⟩, ⟨236, true, (2641/25000)⟩, ⟨148, true, (319461/1000000)⟩, ⟨137, true, (81707/250000)⟩, ⟨137, false, (573943/1000000)⟩, ⟨237, true, (306913/1000000)⟩, ⟨14, true, (41383/125000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 36, [1, 35, 48, 42, 28], ⟨139, true, (126533/1000000)⟩⟩, ⟨.polynomial 8, [43, 38, 5, 39, 27], ⟨157, true, (119689/1000000)⟩⟩, ⟨.polynomial 13, [21, 39, 36, 46, 42, 40, 14], ⟨357, true, (17429/125000)⟩⟩, ⟨.polynomial 17, [53, 3, 40], ⟨14, true, (20693/62500)⟩⟩, ⟨.polynomial 18, [6, 49, 24], ⟨234, true, (43131/125000)⟩⟩, ⟨.polynomial 33, [7, 21, 45], ⟨237, true, (61383/200000)⟩⟩, ⟨.polynomial 21, [4, 40, 23], ⟨156, true, (353517/1000000)⟩⟩, ⟨.polynomial 22, [2], ⟨123, true, (43131/125000)⟩⟩]
def state38 : List Endpoint := [⟨123, true, (43131/125000)⟩, ⟨156, true, (353517/1000000)⟩, ⟨237, true, (61383/200000)⟩, ⟨234, true, (43131/125000)⟩, ⟨14, true, (20693/62500)⟩, ⟨357, true, (17429/125000)⟩, ⟨157, true, (119689/1000000)⟩, ⟨139, true, (126533/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [39, 5, 57, 16, 56, 7, 43], ⟨179, true, (48279/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [39, 48, 56, 22, 5, 53, 12], ⟨146, true, (384077/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [40, 49, 57, 23, 10, 14, 43], ⟨167, true, (140841/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [40, 48, 11, 61, 33, 56, 26], ⟨267, true, (54139/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [38, 2, 53, 32, 4, 58], ⟨126, true, (52017/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [39, 50, 17, 23, 14, 9], ⟨17, true, (145097/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [39, 7, 55, 33, 65, 15], ⟨36, true, (52531/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [20, 4, 55, 56, 7, 9], ⟨236, true, (52821/500000)⟩⟩]
def state39 : List Endpoint := [⟨236, true, (52821/500000)⟩, ⟨36, true, (52531/500000)⟩, ⟨17, true, (145097/1000000)⟩, ⟨126, true, (52017/250000)⟩, ⟨267, true, (54139/500000)⟩, ⟨167, true, (140841/1000000)⟩, ⟨146, true, (384077/1000000)⟩, ⟨179, true, (48279/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨236, true, (52821/500000)⟩, ⟨36, true, (52531/500000)⟩, ⟨17, true, (145097/1000000)⟩, ⟨126, true, (52017/250000)⟩, ⟨267, true, (54139/500000)⟩, ⟨167, true, (140841/1000000)⟩, ⟨179, true, (48279/500000)⟩, ⟨123, true, (43131/125000)⟩, ⟨148, true, (319461/1000000)⟩, ⟨137, false, (573943/1000000)⟩, ⟨146, false, (39709/62500)⟩, ⟨346, true, (18301/125000)⟩, ⟨569, true, (155447/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨38, false, (139504837/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26799/50000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 7, 8, 19, 21, 28, 36, 37, 39, 40, 42, 43, 46, 48, 49, 50, 51, 52, 53, 55, 56, 57, 59, 60, 61, 62, 63, 66, 68] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 26, [32, 2, 23], ⟨14, true, (331097/1000000)⟩⟩, ⟨.polynomial 37, [1, 30, 12], ⟨234, true, (6901/20000)⟩⟩, ⟨.polynomial 27, [2, 6, 27], ⟨237, true, (7673/25000)⟩⟩, ⟨.polynomial 28, [29, 28, 8], ⟨137, true, (326841/1000000)⟩⟩, ⟨.polynomial 7, [37, 32, 3, 11, 20], ⟨13, true, (101989/500000)⟩⟩, ⟨.polynomial 32, [0, 28, 4, 1, 20], ⟨17, true, (145107/1000000)⟩⟩, ⟨.polynomial 38, [36, 24, 9, 28, 35, 12, 16], ⟨279, true, (24609/200000)⟩⟩, ⟨.polynomial 17, [39, 1, 30], ⟨14, true, (331107/1000000)⟩⟩]
def state40 : List Endpoint := [⟨14, true, (331107/1000000)⟩, ⟨279, true, (24609/200000)⟩, ⟨17, true, (145107/1000000)⟩, ⟨13, true, (101989/500000)⟩, ⟨137, true, (326841/1000000)⟩, ⟨237, true, (7673/25000)⟩, ⟨234, true, (6901/20000)⟩, ⟨14, true, (331097/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 22, [6], ⟨123, true, (6901/20000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [26, 33, 40, 10, 3, 5, 28], ⟨167, true, (70423/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [19, 0, 35, 36, 1, 7], ⟨236, true, (105643/1000000)⟩⟩]
def state41 : List Endpoint := [⟨236, true, (105643/1000000)⟩, ⟨167, true, (70423/500000)⟩, ⟨123, true, (6901/20000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5]), (-1,[0]), ((-331107/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor2 : Polynomial := [((-347/500),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor3 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-319461/1000000),[])]
def factor4 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-105643/1000000),[])]
def factor7 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-155447/500000),[])]
def factor8 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-7673/25000),[])]
def factor9 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-24609/200000),[])]
def factor11 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[5]),(-1,[3])]
def factor14 : Polynomial := [(1,[2]),(-1,[4])]
def factor15 : Polynomial := [(1,[4]),(-1,[3])]
def factor16 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state41, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨14, true, (331107/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((331107/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (319461/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((319461/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (105643/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((105643/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (155447/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((155447/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (7673/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((7673/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (24609/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((24609/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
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
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(136347/250000)), ((31/251),(470329/1000000)), ((268023/500000),(220/251)), ((268021/500000),(220/251)), ((268023/500000),(220/251)), ((268021/500000),(220/251)), ((92477/250000),(146381/200000)), ((70149/500000),(28807/62500)), ((4931/20000),(182977/250000)), ((203801/500000),(156699/200000)), ((176879/250000),1), ((31/251),(278517/500000)), ((31/251),(102973/200000)), ((353761/500000),1)]

def box0 : Box := [((31/251),(136347/250000)), ((31/251),(470329/1000000)), ((267969/500000),(220/251)), ((67003/125000),(220/251)), ((536007/1000000),(220/251)), ((26799/50000),(220/251)), ((369857/1000000),(731917/1000000)), ((70149/500000),(115331/250000)), ((49247/200000),(731923/1000000)), ((40737/100000),(156699/200000)), ((707433/1000000),1), ((31/251),(278517/500000)), ((31/251),(102973/200000)), ((707469/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(136347/250000)⟩, ⟨1,10,true,(707433/1000000)⟩, ⟨2,4,true,(536007/1000000)⟩, ⟨3,11,false,(278517/500000)⟩, ⟨4,3,true,(67003/125000)⟩, ⟨5,13,true,(707469/1000000)⟩, ⟨6,7,true,(70149/500000)⟩, ⟨7,12,false,(102973/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(136347/250000)), ((31/251),(470329/1000000)), ((536007/1000000),(220/251)), ((67003/125000),(220/251)), ((67003/125000),(220/251)), ((67003/125000),(220/251)), ((92477/250000),(731917/1000000)), ((70149/500000),(28807/62500)), ((4931/20000),(182977/250000)), ((203801/500000),(156699/200000)), ((707433/1000000),1), ((31/251),(278517/500000)), ((31/251),(102973/200000)), ((707469/1000000),1)]
def cutGroup1 : List Cut := [⟨8,9,true,(203801/500000)⟩, ⟨9,8,false,(182977/250000)⟩, ⟨10,8,true,(4931/20000)⟩, ⟨11,7,false,(28807/62500)⟩, ⟨12,6,true,(92477/250000)⟩, ⟨13,5,true,(67003/125000)⟩, ⟨14,2,true,(536007/1000000)⟩, ⟨15,4,true,(67003/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(136347/250000)), ((31/251),(470329/1000000)), ((107207/200000),(220/251)), ((268021/500000),(220/251)), ((107207/200000),(220/251)), ((268021/500000),(220/251)), ((92477/250000),(146381/200000)), ((70149/500000),(28807/62500)), ((4931/20000),(182977/250000)), ((203801/500000),(156699/200000)), ((176879/250000),1), ((31/251),(278517/500000)), ((31/251),(102973/200000)), ((353753/500000),1)]
def cutGroup2 : List Cut := [⟨1,10,true,(176873/250000)⟩, ⟨2,4,true,(107207/200000)⟩, ⟨4,3,true,(268021/500000)⟩, ⟨5,13,true,(353753/500000)⟩, ⟨16,6,false,(146381/200000)⟩, ⟨13,5,true,(268021/500000)⟩, ⟨14,2,true,(107207/200000)⟩, ⟨1,10,true,(176879/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨2,4,true,(268023/500000)⟩, ⟨5,13,true,(353761/500000)⟩, ⟨14,2,true,(268023/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state41, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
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
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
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
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  exact coordinate_bounds p hbox hs hstate41


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRppmmmppm
