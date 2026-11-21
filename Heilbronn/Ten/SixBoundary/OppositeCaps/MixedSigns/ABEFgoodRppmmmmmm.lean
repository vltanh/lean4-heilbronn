module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFRegion
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFgoodBoundsRppmmm

/-! The scalar contradiction of the AB/EF route Rppmmmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rppmmmmmm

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

open MixedSigns.AB_EF (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,9,8) true, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (5,6,2) true, Bracket.fact (1,7,8) false, Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,8) true, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (1,6,4) true, Bracket.fact (7,0,8) true, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) false hFQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-889302219561/12550000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-15227981645269/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (2,1,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((938375245859/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (3,5,6) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((37270298598397/1380500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (4,6,9) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-8300038895529/2761000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (5,6,8) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  let tb13 := (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (1,6,4) true) :: (Bracket.fact (7,0,8) true) :: (Bracket.fact (2,6,8) false) :: tb5
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨3, .hull 5, .central true, .hull 2, false, true⟩, ⟨4, .central false, .hull 3, .hull 4, false, true⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .hull 6, .central true, .hull 2, false, true⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩]) ht5 (by rfl)
  let tb21 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,8) true) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,6,2) true) :: (Bracket.fact (1,7,8) false) :: (Bracket.fact (6,9,0) true) :: tb13
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨3, .hull 4, .central true, .hull 2, false, false⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .hull 3, .central true, .hull 2, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht13 (by rfl)
  have hf21 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb22 := (Bracket.fact (0,4,7) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨157, false, (6384829/12550000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨27, false, (76338006153053/125500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,7) true (6384829/12550000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 5 1 7 true
              [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8])] ((6384829/12550000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (43898356731/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((43898356731/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (321200918117/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((321200918117/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (1298235891/2761000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((1298235891/2761000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((141208199/251000000))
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
    cap_seed hs (3,4,5) true (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((141208199/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (143004649/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((143004649/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (52720221287/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((52720221287/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52510538899/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52510538899/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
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
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,7) true (1723689/2510000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((1723689/2510000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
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
    cap_seed hs (0,3,4) true (52743206361/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52743206361/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (6101507877911/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((6101507877911/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (76338006153053/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((76338006153053/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (5180129643639/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-5180129643639/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,4,8,9⟩
def clause : Clause := [[(1,[124, 189]), (-1,[128, 149]), (-1,[129, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 4 2 5 1 6
def clause : Clause := [[(-1,[125, 46]), (1,[156, 24]), (-1,[126, 45]), (-1,[256, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 4 2 1 6 9
def clause : Clause := [[(-1,[126, 349]), (-1,[169, 234]), (-1,[269, 134]), (1,[129, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (1,[17, 345]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (-1,[479, 35]), (1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(-1,[146, 357]), (1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 9 4 5 7 8
def clause : Clause := [[(-1,[457, 389]), (-1,[578, 349]), (-1,[478, 359]), (1,[458, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (-1,[134, 256]), (1,[124, 356]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 5 6 2 4 1 8
def clause : Clause := [[(1,[124, 568]), (-1,[148, 256]), (-1,[128, 456]), (-1,[248, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 5 7 2 4 1 8
def clause : Clause := [[(-1,[124, 578]), (1,[148, 257]), (-1,[128, 457]), (-1,[248, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 5 8 4 6 7 9
def clause : Clause := [[(-1,[467, 589]), (1,[679, 458]), (-1,[479, 568]), (-1,[469, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (-1,[134, 267]), (1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 9 2 4 1 8
def clause : Clause := [[(1,[124, 689]), (-1,[148, 269]), (-1,[128, 469]), (-1,[248, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 7 8 3 4 5 1
def clause : Clause := [[(1,[345, 178]), (-1,[145, 378]), (-1,[135, 478]), (-1,[134, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 7 8 3 4 5 6
def clause : Clause := [[(1,[345, 678]), (-1,[456, 378]), (-1,[356, 478]), (-1,[346, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 7 9 2 4 1 8
def clause : Clause := [[(-1,[124, 789]), (1,[148, 279]), (-1,[128, 479]), (-1,[248, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 8 9 2 3 4 1
def clause : Clause := [[(-1,[234, 189]), (1,[134, 289]), (-1,[124, 389]), (-1,[123, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.supportPent (2,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.supportPent (1,9,5,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.supportPent (1,3,8,7,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := earSupportTerms (1,2,3,8,4) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := earSupportTerms (4,8,3,2,1) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨6,0,3,4,1⟩
def clause : Clause := [[(-1,[36, 146]), (-1,[46, 136]), (1,[16, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨6,0,4,1,8⟩
def clause : Clause := [[(-1,[46, 168]), (1,[16, 468]), (-1,[68, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 0 4 3 1 6 8
def clause : Clause := [[(-1,[136, 48]), (1,[168, 34]), (-1,[368, 14]), (-1,[138, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 0 4 5 7 8 9
def clause : Clause := [[(-1,[578, 49]), (1,[789, 45]), (-1,[589, 47]), (-1,[579, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (-1,[469, 12]), (1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(-1,[14]), (1,[16]), (-1,[46]), (1,[146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.supportPent (7,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C81

namespace C82
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (4,5,8) 7
def clause : Clause := [[(1,[458]), (-1,[457]), (-1,[578]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨4,0,1,7,8⟩
def clause : Clause := [[(1,[14, 478]), (-1,[47, 148]), (-1,[48, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 5 7 0 4 8 9
def clause : Clause := [[(-1,[48, 579]), (1,[489, 57]), (-1,[89, 457]), (-1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 7 8 2 4 5 1
def clause : Clause := [[(1,[245, 178]), (-1,[145, 278]), (-1,[125, 478]), (-1,[124, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 0 6 3 5 1 7
def clause : Clause := [[(-1,[135, 67]), (-1,[157, 36]), (1,[137, 56]), (-1,[357, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 3 1 4 5 6 8
def clause : Clause := [[(-1,[456, 138]), (1,[568, 134]), (-1,[468, 135]), (-1,[458, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨5,0,7,8,9⟩
def clause : Clause := [[(1,[57, 589]), (-1,[58, 579]), (-1,[59, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(1,[246, 169]), (-1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (4,5,7,8)
def clause : Clause := [[(-1,[457]), (-1,[478]), (1,[458]), (-1,[578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C105

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,7,2) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,3,8,7,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C50.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C51.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C52.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 1 2 3 8 4 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,2,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,3,8) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 4 8 3 2 1 false (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C81.terms (by
      have h := p.upper_area.1
      norm_num [C81.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    signed_clause hs C105.terms (by
      have h := p.upper_area.2
      norm_num [C105.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [68, 65, 67, 66, 9], ⟨234, true, (54067/500000)⟩⟩, ⟨.polynomial 1, [67, 58, 65, 62, 9], ⟨246, true, (6353/40000)⟩⟩, ⟨.polynomial 2, [85, 51, 84, 53, 22], ⟨356, true, (25599/200000)⟩⟩, ⟨.polynomial 3, [2, 54, 71, 59, 9], ⟨235, true, (71387/500000)⟩⟩, ⟨.polynomial 4, [72, 57, 71, 59, 19], ⟨138, true, (100951/1000000)⟩⟩, ⟨.polynomial 5, [91, 45, 83, 71, 22], ⟨247, true, (120173/1000000)⟩⟩, ⟨.polynomial 6, [5, 45, 72, 59, 12], ⟨248, true, (108057/1000000)⟩⟩, ⟨.polynomial 7, [73, 50, 0, 53, 20], ⟨148, true, (149979/500000)⟩⟩]
def state0 : List Endpoint := [⟨148, true, (149979/500000)⟩, ⟨248, true, (108057/1000000)⟩, ⟨247, true, (120173/1000000)⟩, ⟨138, true, (100951/1000000)⟩, ⟨235, true, (71387/500000)⟩, ⟨356, true, (25599/200000)⟩, ⟨246, true, (6353/40000)⟩, ⟨234, true, (54067/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [64, 40, 59, 50, 13], ⟨359, true, (11843/100000)⟩⟩, ⟨.polynomial 9, [75, 41, 68, 55, 19], ⟨149, true, (59389/500000)⟩⟩, ⟨.polynomial 10, [70, 0, 69, 2, 22], ⟨189, true, (133289/1000000)⟩⟩, ⟨.polynomial 11, [75, 43, 70, 53, 13], ⟨259, true, (19549/200000)⟩⟩, ⟨.polynomial 12, [75, 91, 73, 93, 74, 92, 37], ⟨156, true, (113337/1000000)⟩⟩, ⟨.polynomial 13, [74, 90, 70, 93, 72, 92, 38], ⟨169, true, (112813/1000000)⟩⟩, ⟨.polynomial 14, [75, 66, 0, 13, 71, 69, 22], ⟨346, true, (138353/1000000)⟩⟩, ⟨.polynomial 15, [95, 65, 55, 98, 93, 66, 22], ⟨17, true, (196277/1000000)⟩⟩]
def state1 : List Endpoint := [⟨17, true, (196277/1000000)⟩, ⟨346, true, (138353/1000000)⟩, ⟨169, true, (112813/1000000)⟩, ⟨156, true, (113337/1000000)⟩, ⟨259, true, (19549/200000)⟩, ⟨189, true, (133289/1000000)⟩, ⟨149, true, (59389/500000)⟩, ⟨359, true, (11843/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [94, 7, 51, 99, 93, 66, 23], ⟨79, true, (71773/500000)⟩⟩, ⟨.polynomial 17, [58, 67, 55, 68, 57, 14, 24], ⟨167, true, (139589/1000000)⟩⟩, ⟨.polynomial 18, [62, 65, 49, 70, 54, 9, 22], ⟨379, true, (97/1000)⟩⟩, ⟨.polynomial 19, [18, 6, 74, 81, 87, 64, 31], ⟨356, true, (149203/1000000)⟩⟩, ⟨.polynomial 20, [12, 82, 80, 65, 13, 7, 32], ⟨568, true, (8413/62500)⟩⟩, ⟨.polynomial 21, [87, 52, 81, 65, 14, 54, 24], ⟨257, true, (133519/1000000)⟩⟩, ⟨.polynomial 22, [88, 52, 12, 0, 81, 66, 33], ⟨157, true, (121333/1000000)⟩⟩, ⟨.polynomial 23, [61, 52, 58, 2, 60, 54, 27], ⟨679, true, (501/5000)⟩⟩]
def state2 : List Endpoint := [⟨679, true, (501/5000)⟩, ⟨157, true, (121333/1000000)⟩, ⟨257, true, (133519/1000000)⟩, ⟨568, true, (8413/62500)⟩, ⟨356, true, (149203/1000000)⟩, ⟨379, true, (97/1000)⟩, ⟨167, true, (139589/1000000)⟩, ⟨79, true, (71773/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [23, 6, 79, 82, 92, 62, 36], ⟨367, true, (23309/250000)⟩⟩, ⟨.polynomial 25, [17, 82, 85, 62, 18, 11, 37], ⟨689, true, (8409/62500)⟩⟩, ⟨.polynomial 26, [72, 74, 77, 62, 81, 57, 33], ⟨178, true, (82517/500000)⟩⟩, ⟨.polynomial 27, [72, 75, 7, 63, 12, 58, 34], ⟨678, true, (11707/125000)⟩⟩, ⟨.polynomial 28, [94, 54, 88, 63, 21, 55, 31], ⟨279, true, (133519/1000000)⟩⟩, ⟨.polynomial 29, [28, 18, 95, 76, 97, 63, 35], ⟨289, true, (17889/100000)⟩⟩, ⟨.polynomial 30, [114, 109, 28], ⟨24, true, (13793/40000)⟩⟩, ⟨.polynomial 31, [113, 110, 16], ⟨34, true, (324353/1000000)⟩⟩]
def state3 : List Endpoint := [⟨34, true, (324353/1000000)⟩, ⟨24, true, (13793/40000)⟩, ⟨289, true, (17889/100000)⟩, ⟨279, true, (133519/1000000)⟩, ⟨678, true, (11707/125000)⟩, ⟨178, true, (82517/500000)⟩, ⟨689, true, (8409/62500)⟩, ⟨367, true, (23309/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [114, 103, 7], ⟨37, true, (69809/250000)⟩⟩, ⟨.polynomial 33, [111, 17, 73], ⟨14, true, (382277/1000000)⟩⟩, ⟨.polynomial 34, [112, 17, 69], ⟨49, true, (164773/500000)⟩⟩, ⟨.polynomial 35, [106, 105, 7], ⟨78, true, (34957/125000)⟩⟩, ⟨.polynomial 36, [106, 105, 10], ⟨89, true, (10017/31250)⟩⟩, ⟨.polynomial 37, [49, 31, 77], ⟨127, false, (331661/500000)⟩⟩, ⟨.polynomial 38, [32, 9, 73], ⟨249, true, (86673/250000)⟩⟩, ⟨.polynomial 39, [101, 100, 26], ⟨125, true, (299337/1000000)⟩⟩]
def state4 : List Endpoint := [⟨125, true, (299337/1000000)⟩, ⟨249, true, (86673/250000)⟩, ⟨127, false, (331661/500000)⟩, ⟨89, true, (10017/31250)⟩, ⟨78, true, (34957/125000)⟩, ⟨49, true, (164773/500000)⟩, ⟨14, true, (382277/1000000)⟩, ⟨37, true, (69809/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [101, 98, 22], ⟨127, true, (325589/1000000)⟩⟩, ⟨.polynomial 41, [102, 98, 27], ⟨129, true, (298813/1000000)⟩⟩, ⟨.polynomial 42, [96, 23, 77], ⟨349, true, (283/1000)⟩⟩, ⟨.polynomial 43, [83, 81, 25], ⟨146, true, (325589/1000000)⟩⟩, ⟨.polynomial 44, [84, 80, 17], ⟨148, true, (175517/500000)⟩⟩, ⟨.polynomial 45, [83, 80, 21], ⟨469, true, (1431/5000)⟩⟩, ⟨.polynomial 46, [12, 64], ⟨15, true, (31109/250000)⟩⟩, ⟨.polynomial 47, [115, 9], ⟨237, true, (49047/500000)⟩⟩]
def state5 : List Endpoint := [⟨237, true, (49047/500000)⟩, ⟨15, true, (31109/250000)⟩, ⟨469, true, (1431/5000)⟩, ⟨148, true, (175517/500000)⟩, ⟨146, true, (325589/1000000)⟩, ⟨349, true, (283/1000)⟩, ⟨129, true, (298813/1000000)⟩, ⟨127, true, (325589/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨237, true, (49047/500000)⟩, ⟨15, true, (31109/250000)⟩, ⟨469, true, (1431/5000)⟩, ⟨148, true, (175517/500000)⟩, ⟨146, true, (325589/1000000)⟩, ⟨349, true, (283/1000)⟩, ⟨129, true, (298813/1000000)⟩, ⟨127, true, (325589/1000000)⟩, ⟨125, true, (299337/1000000)⟩, ⟨249, true, (86673/250000)⟩, ⟨127, false, (331661/500000)⟩, ⟨89, true, (10017/31250)⟩, ⟨78, true, (34957/125000)⟩, ⟨49, true, (164773/500000)⟩, ⟨14, true, (382277/1000000)⟩, ⟨37, true, (69809/250000)⟩, ⟨34, true, (324353/1000000)⟩, ⟨24, true, (13793/40000)⟩, ⟨289, true, (17889/100000)⟩, ⟨689, true, (8409/62500)⟩, ⟨157, true, (121333/1000000)⟩, ⟨257, true, (133519/1000000)⟩, ⟨379, true, (97/1000)⟩, ⟨17, true, (196277/1000000)⟩, ⟨259, true, (19549/200000)⟩, ⟨149, true, (59389/500000)⟩, ⟨359, true, (11843/100000)⟩, ⟨248, true, (108057/1000000)⟩, ⟨138, true, (100951/1000000)⟩, ⟨235, true, (71387/500000)⟩, ⟨246, true, (6353/40000)⟩, ⟨234, true, (54067/500000)⟩, ⟨157, false, (6384829/12550000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨27, false, (76338006153053/125500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 25, 26, 29, 32, 36, 38, 39, 41, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 76, 77, 79, 80, 82, 83, 84, 86, 88, 90, 92, 94, 95, 96, 97, 98, 99, 101, 103, 105, 106, 108, 109, 110, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 130, 131, 132, 133, 135] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [6, 10], ⟨179, true, (5253/50000)⟩⟩, ⟨.polynomial 49, [75, 33], ⟨137, true, (54971/250000)⟩⟩, ⟨.polynomial 50, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 51, [], ⟨19, false, (249/1000)⟩⟩, ⟨.polynomial 52, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [61, 83, 92, 102, 93, 11, 4], ⟨169, true, (126311/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 0,1, false⟩, [61, 83, 91, 103, 1, 2], ⟨16, false, (51813/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [62, 84, 92, 104, 103, 36, 33], ⟨356, true, (181611/1000000)⟩⟩]
def state6 : List Endpoint := [⟨356, true, (181611/1000000)⟩, ⟨16, false, (51813/250000)⟩, ⟨169, true, (126311/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨137, true, (54971/250000)⟩, ⟨179, true, (5253/50000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [63, 85, 93, 105, 23, 8, 30], ⟨367, true, (127737/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 7,8, true⟩, [62, 1, 101, 104, 21, 80, 69], ⟨678, true, (5267/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,2, true⟩, [62, 82, 100, 105, 7, 5], ⟨26, false, (106957/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [62, 2, 98, 106, 12, 85, 31], ⟨156, true, (32943/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [61, 78, 35, 105, 29, 94], ⟨247, true, (128303/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [62, 79, 36, 106, 29, 89], ⟨347, true, (23521/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [62, 72, 100, 104, 113, 98, 97], ⟨236, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [61, 87, 95, 0, 39, 41, 76], ⟨569, true, (97251/1000000)⟩⟩]
def state7 : List Endpoint := [⟨569, true, (97251/1000000)⟩, ⟨236, true, (28993/250000)⟩, ⟨347, true, (23521/250000)⟩, ⟨247, true, (128303/1000000)⟩, ⟨156, true, (32943/200000)⟩, ⟨26, false, (106957/500000)⟩, ⟨678, true, (5267/40000)⟩, ⟨367, true, (127737/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [60, 20, 96, 46, 99, 91, 44], ⟨368, true, (2361/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [61, 83, 24, 4, 41, 84, 78], ⟨579, true, (93503/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [58, 12, 95, 98, 100, 27], ⟨246, true, (84937/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [59, 13, 96, 99, 50, 95, 24], ⟨346, true, (190427/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [60, 14, 97, 100, 64, 45], ⟨146, false, (285481/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,8, true⟩, [61, 15, 98, 101, 48, 24, 83], ⟨468, true, (87811/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [62, 16, 99, 102, 43, 42, 4], ⟨567, true, (106917/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [61, 89, 21, 9, 49, 90, 84], ⟨579, true, (47849/500000)⟩⟩]
def state8 : List Endpoint := [⟨579, true, (47849/500000)⟩, ⟨567, true, (106917/1000000)⟩, ⟨468, true, (87811/500000)⟩, ⟨146, false, (285481/500000)⟩, ⟨346, true, (190427/1000000)⟩, ⟨246, true, (84937/500000)⟩, ⟨579, true, (93503/1000000)⟩, ⟨368, true, (2361/25000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨579, true, (47849/500000)⟩, ⟨567, true, (106917/1000000)⟩, ⟨468, true, (87811/500000)⟩, ⟨146, false, (285481/500000)⟩, ⟨346, true, (190427/1000000)⟩, ⟨246, true, (84937/500000)⟩, ⟨368, true, (2361/25000)⟩, ⟨569, true, (97251/1000000)⟩, ⟨236, true, (28993/250000)⟩, ⟨156, true, (32943/200000)⟩, ⟨26, false, (106957/500000)⟩, ⟨678, true, (5267/40000)⟩, ⟨356, true, (181611/1000000)⟩, ⟨16, false, (51813/250000)⟩, ⟨169, true, (126311/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨15, true, (31109/250000)⟩, ⟨469, true, (1431/5000)⟩, ⟨148, true, (175517/500000)⟩, ⟨146, true, (325589/1000000)⟩, ⟨349, true, (283/1000)⟩, ⟨125, true, (299337/1000000)⟩, ⟨249, true, (86673/250000)⟩, ⟨89, true, (10017/31250)⟩, ⟨49, true, (164773/500000)⟩, ⟨14, true, (382277/1000000)⟩, ⟨289, true, (17889/100000)⟩, ⟨689, true, (8409/62500)⟩, ⟨157, true, (121333/1000000)⟩, ⟨259, true, (19549/200000)⟩, ⟨359, true, (11843/100000)⟩, ⟨138, true, (100951/1000000)⟩, ⟨234, true, (54067/500000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 13, 14, 16, 17, 18, 19, 25, 26, 27, 28, 29, 32, 33, 35, 37, 38, 42, 43, 44, 48, 50, 52, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 74, 75, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 110, 111, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 0,1, true⟩, [36, 55, 59, 63, 25, 16, 80], ⟨17, true, (206003/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [37, 56, 60, 64, 25, 83, 24], ⟨79, true, (18479/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,1, true⟩, [38, 57, 61, 65, 77, 23, 74], ⟨127, true, (365103/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [39, 58, 62, 66, 25, 32, 29], ⟨279, true, (20379/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [40, 59, 63, 67, 8, 16, 10], ⟨367, true, (65333/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [41, 60, 64, 68, 25, 35, 70], ⟨379, true, (135609/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [42, 61, 65, 69, 25, 15, 59], ⟨167, true, (153187/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [43, 62, 66, 70, 24, 14, 34], ⟨679, true, (70999/500000)⟩⟩]
def state9 : List Endpoint := [⟨679, true, (70999/500000)⟩, ⟨167, true, (153187/1000000)⟩, ⟨379, true, (135609/1000000)⟩, ⟨367, true, (65333/500000)⟩, ⟨279, true, (20379/125000)⟩, ⟨127, true, (365103/1000000)⟩, ⟨79, true, (18479/100000)⟩, ⟨17, true, (206003/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, true⟩, [11, 1, 68, 69, 60, 23, 18], ⟨27, false, (540623/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [12, 2, 69, 70, 41, 86, 17], ⟨237, true, (137241/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [13, 3, 70, 71, 85, 15], ⟨247, true, (14071/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [14, 4, 71, 72, 81, 15], ⟨347, true, (20453/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [15, 5, 72, 73, 81, 43, 18], ⟨378, true, (94529/1000000)⟩⟩, ⟨.polynomial 53, [88, 48], ⟨128, true, (289059/1000000)⟩⟩, ⟨.polynomial 54, [32, 58], ⟨248, true, (56307/500000)⟩⟩, ⟨.polynomial 55, [100, 94, 10], ⟨37, true, (158333/500000)⟩⟩]
def state10 : List Endpoint := [⟨37, true, (158333/500000)⟩, ⟨248, true, (56307/500000)⟩, ⟨128, true, (289059/1000000)⟩, ⟨378, true, (94529/1000000)⟩, ⟨347, true, (20453/200000)⟩, ⟨247, true, (14071/100000)⟩, ⟨237, true, (137241/1000000)⟩, ⟨27, false, (540623/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [99, 15, 77], ⟨14, true, (392003/1000000)⟩⟩, ⟨.polynomial 57, [101, 95, 19], ⟨48, true, (180811/500000)⟩⟩, ⟨.polynomial 58, [101, 16, 76], ⟨49, true, (37079/100000)⟩⟩, ⟨.polynomial 59, [98, 97, 30], ⟨78, true, (12707/40000)⟩⟩, ⟨.polynomial 60, [28, 93, 86], ⟨123, true, (75493/250000)⟩⟩, ⟨.polynomial 61, [10, 17, 79], ⟨249, true, (198371/500000)⟩⟩, ⟨.polynomial 62, [96, 95, 31], ⟨125, true, (70143/200000)⟩⟩, ⟨.polynomial 63, [96, 94, 37], ⟨129, true, (312311/1000000)⟩⟩]
def state11 : List Endpoint := [⟨129, true, (312311/1000000)⟩, ⟨125, true, (70143/200000)⟩, ⟨249, true, (198371/500000)⟩, ⟨123, true, (75493/250000)⟩, ⟨78, true, (12707/40000)⟩, ⟨49, true, (37079/100000)⟩, ⟨48, true, (180811/500000)⟩, ⟨14, true, (392003/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 64, [12, 91, 87], ⟨345, true, (57653/200000)⟩⟩, ⟨.polynomial 65, [13, 19, 83], ⟨349, true, (165437/500000)⟩⟩, ⟨.polynomial 66, [89, 86, 27], ⟨456, true, (292917/1000000)⟩⟩, ⟨.polynomial 67, [88, 87, 20], ⟨146, true, (339187/1000000)⟩⟩, ⟨.polynomial 68, [88, 86, 20], ⟨469, true, (163999/500000)⟩⟩, ⟨.polynomial 0, [8, 14, 105, 104, 70], ⟨234, true, (23553/200000)⟩⟩, ⟨.polynomial 1, [105, 101, 8, 103, 70], ⟨246, true, (44511/250000)⟩⟩, ⟨.polynomial 4, [10, 100, 107, 101, 77], ⟨138, true, (26047/250000)⟩⟩]
def state12 : List Endpoint := [⟨138, true, (26047/250000)⟩, ⟨246, true, (44511/250000)⟩, ⟨234, true, (23553/200000)⟩, ⟨469, true, (163999/500000)⟩, ⟨146, true, (339187/1000000)⟩, ⟨456, true, (292917/1000000)⟩, ⟨349, true, (165437/500000)⟩, ⟨345, true, (57653/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨138, true, (26047/250000)⟩, ⟨246, true, (44511/250000)⟩, ⟨234, true, (23553/200000)⟩, ⟨469, true, (163999/500000)⟩, ⟨146, true, (339187/1000000)⟩, ⟨456, true, (292917/1000000)⟩, ⟨349, true, (165437/500000)⟩, ⟨345, true, (57653/200000)⟩, ⟨129, true, (312311/1000000)⟩, ⟨125, true, (70143/200000)⟩, ⟨249, true, (198371/500000)⟩, ⟨123, true, (75493/250000)⟩, ⟨78, true, (12707/40000)⟩, ⟨49, true, (37079/100000)⟩, ⟨48, true, (180811/500000)⟩, ⟨14, true, (392003/1000000)⟩, ⟨37, true, (158333/500000)⟩, ⟨128, true, (289059/1000000)⟩, ⟨378, true, (94529/1000000)⟩, ⟨237, true, (137241/1000000)⟩, ⟨27, false, (540623/1000000)⟩, ⟨379, true, (135609/1000000)⟩, ⟨279, true, (20379/125000)⟩, ⟨127, true, (365103/1000000)⟩, ⟨579, true, (47849/500000)⟩, ⟨146, false, (285481/500000)⟩, ⟨368, true, (2361/25000)⟩, ⟨356, true, (181611/1000000)⟩, ⟨16, false, (51813/250000)⟩, ⟨12, false, (249/1000)⟩, ⟨148, true, (175517/500000)⟩, ⟨157, true, (121333/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 22, 23, 26, 28, 29, 32, 35, 38, 44, 45, 47, 50, 60, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 6, [2, 30, 73, 68, 37], ⟨248, true, (120801/1000000)⟩⟩, ⟨.polynomial 69, [74, 60, 2, 61, 26], ⟨247, true, (142041/1000000)⟩⟩, ⟨.polynomial 8, [9, 57, 69, 63, 38], ⟨359, true, (119961/1000000)⟩⟩, ⟨.polynomial 9, [76, 58, 11, 66, 44], ⟨149, true, (61857/500000)⟩⟩, ⟨.polynomial 10, [21, 0, 12, 34, 47], ⟨189, true, (165879/1000000)⟩⟩, ⟨.polynomial 70, [86, 9, 85, 70, 33], ⟨346, true, (96967/500000)⟩⟩, ⟨.polynomial 71, [86, 58, 81, 10, 34], ⟨468, true, (96967/500000)⟩⟩, ⟨.polynomial 11, [17, 62, 15, 68, 40], ⟨259, true, (24841/200000)⟩⟩]
def state13 : List Endpoint := [⟨259, true, (24841/200000)⟩, ⟨468, true, (96967/500000)⟩, ⟨346, true, (96967/500000)⟩, ⟨189, true, (165879/1000000)⟩, ⟨149, true, (61857/500000)⟩, ⟨359, true, (119961/1000000)⟩, ⟨247, true, (142041/1000000)⟩, ⟨248, true, (120801/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 13, [79, 21, 78, 23, 16, 88, 59], ⟨169, true, (28981/200000)⟩⟩, ⟨.polynomial 72, [74, 23, 35, 24, 9, 89, 58], ⟨168, true, (47983/500000)⟩⟩, ⟨.polynomial 73, [64, 23, 63, 89, 34, 24, 57], ⟨789, true, (22533/200000)⟩⟩, ⟨.polynomial 74, [91, 19, 14, 95, 24, 82, 54], ⟨69, true, (53641/500000)⟩⟩, ⟨.polynomial 15, [27, 78, 72, 94, 91, 79, 50], ⟨17, true, (107479/500000)⟩⟩, ⟨.polynomial 17, [17, 79, 72, 80, 73, 40, 51], ⟨167, true, (158401/1000000)⟩⟩, ⟨.polynomial 21, [87, 68, 31, 76, 13, 45, 48], ⟨257, true, (1761/12500)⟩⟩, ⟨.polynomial 22, [88, 39, 11, 0, 23, 77, 57], ⟨157, true, (25759/200000)⟩⟩]
def state14 : List Endpoint := [⟨157, true, (25759/200000)⟩, ⟨257, true, (1761/12500)⟩, ⟨167, true, (158401/1000000)⟩, ⟨17, true, (107479/500000)⟩, ⟨69, true, (53641/500000)⟩, ⟨789, true, (22533/200000)⟩, ⟨168, true, (47983/500000)⟩, ⟨169, true, (28981/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 25, [46, 86, 33, 19, 15, 7, 59], ⟨689, true, (41347/250000)⟩⟩, ⟨.polynomial 26, [80, 35, 84, 75, 86, 71, 55], ⟨178, true, (16537/100000)⟩⟩, ⟨.polynomial 29, [20, 13, 91, 82, 29, 74, 55], ⟨289, true, (38409/200000)⟩⟩, ⟨.polynomial 30, [102, 99, 20], ⟨24, true, (91011/250000)⟩⟩, ⟨.polynomial 31, [101, 100, 14], ⟨34, true, (189967/500000)⟩⟩, ⟨.polynomial 75, [101, 49, 46], ⟨14, false, (342607/500000)⟩⟩, ⟨.polynomial 33, [101, 9, 82], ⟨14, true, (200479/500000)⟩⟩, ⟨.polynomial 76, [103, 98, 16], ⟨48, true, (189967/500000)⟩⟩]
def state15 : List Endpoint := [⟨48, true, (189967/500000)⟩, ⟨14, true, (200479/500000)⟩, ⟨14, false, (342607/500000)⟩, ⟨34, true, (189967/500000)⟩, ⟨24, true, (91011/250000)⟩, ⟨289, true, (38409/200000)⟩, ⟨178, true, (16537/100000)⟩, ⟨689, true, (41347/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 36, [99, 12, 7], ⟨89, true, (36567/100000)⟩⟩, ⟨.polynomial 38, [23, 47, 82], ⟨249, true, (398073/1000000)⟩⟩, ⟨.polynomial 41, [97, 96, 17], ⟨129, true, (66181/200000)⟩⟩, ⟨.polynomial 43, [87, 86, 13], ⟨146, true, (344401/1000000)⟩⟩, ⟨.polynomial 44, [88, 86, 10], ⟨148, true, (35137/100000)⟩⟩, ⟨.polynomial 77, [87, 86, 18], ⟨489, true, (59733/200000)⟩⟩, ⟨.polynomial 78, [6, 81], ⟨248, true, (123673/1000000)⟩⟩, ⟨.polynomial 79, [43, 51], ⟨278, true, (149793/1000000)⟩⟩]
def state16 : List Endpoint := [⟨278, true, (149793/1000000)⟩, ⟨248, true, (123673/1000000)⟩, ⟨489, true, (59733/200000)⟩, ⟨148, true, (35137/100000)⟩, ⟨146, true, (344401/1000000)⟩, ⟨129, true, (66181/200000)⟩, ⟨249, true, (398073/1000000)⟩, ⟨89, true, (36567/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 46, [9, 79], ⟨15, true, (130517/1000000)⟩⟩, ⟨.polynomial 80, [38, 58], ⟨145, true, (16179/125000)⟩⟩, ⟨.polynomial 81, [0], ⟨134, false, (108821/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [85, 105, 23, 118, 51, 54, 56], ⟨367, true, (166281/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [86, 106, 24, 119, 12, 5, 6], ⟨468, true, (97989/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [87, 107, 25, 120, 49, 5, 26], ⟨678, true, (77109/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [86, 2, 114, 119, 5, 105, 22], ⟨156, true, (171007/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [17, 99, 26, 118, 90, 68], ⟨27, false, (536497/1000000)⟩⟩]
def state17 : List Endpoint := [⟨27, false, (536497/1000000)⟩, ⟨156, true, (171007/1000000)⟩, ⟨678, true, (77109/500000)⟩, ⟨468, true, (97989/500000)⟩, ⟨367, true, (166281/1000000)⟩, ⟨134, false, (108821/125000)⟩, ⟨145, true, (16179/125000)⟩, ⟨15, true, (130517/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨27, false, (536497/1000000)⟩, ⟨156, true, (171007/1000000)⟩, ⟨678, true, (77109/500000)⟩, ⟨468, true, (97989/500000)⟩, ⟨367, true, (166281/1000000)⟩, ⟨134, false, (108821/125000)⟩, ⟨145, true, (16179/125000)⟩, ⟨278, true, (149793/1000000)⟩, ⟨248, true, (123673/1000000)⟩, ⟨148, true, (35137/100000)⟩, ⟨146, true, (344401/1000000)⟩, ⟨129, true, (66181/200000)⟩, ⟨249, true, (398073/1000000)⟩, ⟨89, true, (36567/100000)⟩, ⟨48, true, (189967/500000)⟩, ⟨14, true, (200479/500000)⟩, ⟨14, false, (342607/500000)⟩, ⟨34, true, (189967/500000)⟩, ⟨24, true, (91011/250000)⟩, ⟨289, true, (38409/200000)⟩, ⟨178, true, (16537/100000)⟩, ⟨689, true, (41347/250000)⟩, ⟨157, true, (25759/200000)⟩, ⟨257, true, (1761/12500)⟩, ⟨17, true, (107479/500000)⟩, ⟨789, true, (22533/200000)⟩, ⟨168, true, (47983/500000)⟩, ⟨169, true, (28981/200000)⟩, ⟨259, true, (24841/200000)⟩, ⟨149, true, (61857/500000)⟩, ⟨359, true, (119961/1000000)⟩, ⟨138, true, (26047/250000)⟩, ⟨246, true, (44511/250000)⟩, ⟨234, true, (23553/200000)⟩, ⟨469, true, (163999/500000)⟩, ⟨349, true, (165437/500000)⟩, ⟨125, true, (70143/200000)⟩, ⟨123, true, (75493/250000)⟩, ⟨49, true, (37079/100000)⟩, ⟨128, true, (289059/1000000)⟩, ⟨127, true, (365103/1000000)⟩, ⟨16, false, (51813/250000)⟩, ⟨12, false, (249/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 30, 31, 32, 36, 37, 40, 41, 42, 43, 46, 49, 51, 53, 57, 63, 68, 69, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 97, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [16, 67, 24, 85, 18, 79], ⟨247, true, (143601/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [17, 68, 25, 86, 18, 76], ⟨347, true, (55467/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [18, 69, 26, 87, 16, 11], ⟨478, true, (19851/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [59, 29, 84, 86, 94, 40, 83], ⟨236, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [57, 14, 81, 36, 84, 78, 35], ⟨368, true, (11909/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [58, 15, 82, 37, 33, 73, 69], ⟨569, true, (105261/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [59, 73, 46, 5, 34, 74, 70], ⟨579, true, (9631/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [56, 34, 83, 84, 86, 19], ⟨246, true, (178261/1000000)⟩⟩]
def state18 : List Endpoint := [⟨246, true, (178261/1000000)⟩, ⟨579, true, (9631/100000)⟩, ⟨569, true, (105261/1000000)⟩, ⟨368, true, (11909/125000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨478, true, (19851/200000)⟩, ⟨347, true, (55467/500000)⟩, ⟨247, true, (143601/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [57, 35, 84, 85, 41, 83, 43], ⟨346, true, (25591/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [58, 36, 85, 86, 62, 38], ⟨146, false, (142539/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [59, 37, 86, 87, 33, 32, 3], ⟨567, true, (28237/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [57, 74, 8, 80, 49, 95, 24], ⟨79, true, (201873/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,1, true⟩, [58, 75, 9, 81, 91, 48, 51], ⟨127, true, (76433/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [59, 76, 10, 82, 25, 41, 32], ⟨279, true, (19179/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [60, 77, 11, 83, 89, 87, 45], ⟨137, true, (240437/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [61, 78, 12, 84, 50, 45, 85], ⟨379, true, (145739/1000000)⟩⟩]
def state19 : List Endpoint := [⟨379, true, (145739/1000000)⟩, ⟨137, true, (240437/1000000)⟩, ⟨279, true, (19179/100000)⟩, ⟨127, true, (76433/200000)⟩, ⟨79, true, (201873/1000000)⟩, ⟨567, true, (28237/250000)⟩, ⟨146, false, (142539/250000)⟩, ⟨346, true, (25591/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [62, 79, 13, 85, 26, 17, 42], ⟨167, true, (160943/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [63, 80, 14, 86, 51, 11, 38], ⟨679, true, (161207/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [8, 1, 84, 85, 51, 55, 14], ⟨237, true, (147981/1000000)⟩⟩, ⟨.polynomial 82, [108, 105, 11], ⟨24, true, (364261/1000000)⟩⟩, ⟨.polynomial 83, [107, 106, 11], ⟨34, true, (48841/125000)⟩⟩, ⟨.polynomial 55, [108, 103, 25], ⟨37, true, (352281/1000000)⟩⟩, ⟨.polynomial 57, [108, 103, 25], ⟨48, true, (190989/500000)⟩⟩, ⟨.polynomial 58, [108, 11, 88], ⟨49, true, (387873/1000000)⟩⟩]
def state20 : List Endpoint := [⟨49, true, (387873/1000000)⟩, ⟨48, true, (190989/500000)⟩, ⟨37, true, (352281/1000000)⟩, ⟨34, true, (48841/125000)⟩, ⟨24, true, (364261/1000000)⟩, ⟨237, true, (147981/1000000)⟩, ⟨679, true, (161207/1000000)⟩, ⟨167, true, (160943/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 59, [106, 105, 26], ⟨78, true, (170109/500000)⟩⟩, ⟨.polynomial 60, [21, 102, 96], ⟨123, true, (304809/1000000)⟩⟩, ⟨.polynomial 84, [25, 49, 95], ⟨245, true, (377481/1000000)⟩⟩, ⟨.polynomial 61, [26, 13, 92], ⟨249, true, (428391/1000000)⟩⟩, ⟨.polynomial 62, [106, 105, 29], ⟨125, true, (357007/1000000)⟩⟩, ⟨.polynomial 64, [27, 101, 98], ⟨345, true, (148467/500000)⟩⟩, ⟨.polynomial 85, [28, 15, 97], ⟨134, true, (444371/1000000)⟩⟩, ⟨.polynomial 66, [100, 97, 20], ⟨456, true, (74737/250000)⟩⟩]
def state21 : List Endpoint := [⟨456, true, (74737/250000)⟩, ⟨134, true, (444371/1000000)⟩, ⟨345, true, (148467/500000)⟩, ⟨125, true, (357007/1000000)⟩, ⟨249, true, (428391/1000000)⟩, ⟨245, true, (377481/1000000)⟩, ⟨123, true, (304809/1000000)⟩, ⟨78, true, (170109/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨456, true, (74737/250000)⟩, ⟨134, true, (444371/1000000)⟩, ⟨345, true, (148467/500000)⟩, ⟨125, true, (357007/1000000)⟩, ⟨249, true, (428391/1000000)⟩, ⟨245, true, (377481/1000000)⟩, ⟨123, true, (304809/1000000)⟩, ⟨78, true, (170109/500000)⟩, ⟨49, true, (387873/1000000)⟩, ⟨48, true, (190989/500000)⟩, ⟨37, true, (352281/1000000)⟩, ⟨34, true, (48841/125000)⟩, ⟨24, true, (364261/1000000)⟩, ⟨237, true, (147981/1000000)⟩, ⟨679, true, (161207/1000000)⟩, ⟨167, true, (160943/1000000)⟩, ⟨379, true, (145739/1000000)⟩, ⟨137, true, (240437/1000000)⟩, ⟨279, true, (19179/100000)⟩, ⟨127, true, (76433/200000)⟩, ⟨146, false, (142539/250000)⟩, ⟨579, true, (9631/100000)⟩, ⟨368, true, (11909/125000)⟩, ⟨478, true, (19851/200000)⟩, ⟨27, false, (536497/1000000)⟩, ⟨134, false, (108821/125000)⟩, ⟨145, true, (16179/125000)⟩, ⟨278, true, (149793/1000000)⟩, ⟨248, true, (123673/1000000)⟩, ⟨129, true, (66181/200000)⟩, ⟨89, true, (36567/100000)⟩, ⟨14, true, (200479/500000)⟩, ⟨14, false, (342607/500000)⟩, ⟨178, true, (16537/100000)⟩, ⟨157, true, (25759/200000)⟩, ⟨789, true, (22533/200000)⟩, ⟨168, true, (47983/500000)⟩, ⟨128, true, (289059/1000000)⟩, ⟨16, false, (51813/250000)⟩, ⟨12, false, (249/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 25, 27, 29, 32, 37, 38, 39, 40, 43, 45, 47, 48, 52, 54, 57, 58, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 86, [66, 23, 60], ⟨458, true, (57051/200000)⟩⟩, ⟨.polynomial 67, [65, 64, 16], ⟨146, true, (346943/1000000)⟩⟩, ⟨.polynomial 87, [66, 25, 35], ⟨148, true, (2861/8000)⟩⟩, ⟨.polynomial 68, [66, 65, 17], ⟨469, true, (347207/1000000)⟩⟩, ⟨.polynomial 88, [27, 66, 39], ⟨489, true, (7623/25000)⟩⟩, ⟨.polynomial 0, [11, 33, 81, 80, 52], ⟨234, true, (4887/40000)⟩⟩, ⟨.polynomial 1, [81, 78, 10, 79, 52], ⟨246, true, (18321/100000)⟩⟩, ⟨.polynomial 4, [13, 78, 83, 8, 59], ⟨138, true, (105567/1000000)⟩⟩]
def state22 : List Endpoint := [⟨138, true, (105567/1000000)⟩, ⟨246, true, (18321/100000)⟩, ⟨234, true, (4887/40000)⟩, ⟨489, true, (7623/25000)⟩, ⟨469, true, (347207/1000000)⟩, ⟨148, true, (2861/8000)⟩, ⟨146, true, (346943/1000000)⟩, ⟨458, true, (57051/200000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 5, [20, 72, 89, 83, 40], ⟨247, true, (143631/1000000)⟩⟩, ⟨.polynomial 89, [20, 73, 90, 10, 41], ⟨347, true, (56671/500000)⟩⟩, ⟨.polynomial 90, [91, 7, 19, 74, 42], ⟨478, true, (100381/1000000)⟩⟩, ⟨.polynomial 91, [5, 10, 16, 82, 56], ⟨248, true, (124349/1000000)⟩⟩, ⟨.polynomial 8, [14, 73, 82, 77, 56], ⟨359, true, (60697/500000)⟩⟩, ⟨.polynomial 9, [88, 74, 42, 39, 61], ⟨149, true, (64411/500000)⟩⟩, ⟨.polynomial 10, [51, 0, 43, 11, 64], ⟨189, true, (177499/1000000)⟩⟩, ⟨.polynomial 71, [97, 51, 92, 13, 53], ⟨468, true, (99373/500000)⟩⟩]
def state23 : List Endpoint := [⟨468, true, (99373/500000)⟩, ⟨189, true, (177499/1000000)⟩, ⟨149, true, (64411/500000)⟩, ⟨359, true, (60697/500000)⟩, ⟨248, true, (124349/1000000)⟩, ⟨478, true, (100381/1000000)⟩, ⟨347, true, (56671/500000)⟩, ⟨247, true, (143631/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 11, [20, 77, 45, 81, 57], ⟨259, true, (66503/500000)⟩⟩, ⟨.polynomial 13, [90, 25, 89, 48, 46, 99, 75], ⟨169, true, (3773/25000)⟩⟩, ⟨.polynomial 72, [86, 27, 40, 49, 10, 100, 74], ⟨168, true, (99789/1000000)⟩⟩, ⟨.polynomial 73, [79, 27, 78, 100, 40, 28, 73], ⟨789, true, (118129/1000000)⟩⟩, ⟨.polynomial 74, [102, 49, 16, 106, 28, 93, 70], ⟨69, true, (22621/200000)⟩⟩, ⟨.polynomial 15, [52, 90, 85, 105, 102, 91, 66], ⟨17, true, (108219/500000)⟩⟩, ⟨.polynomial 92, [31, 43, 52, 88, 30, 82, 62], ⟨57, true, (153371/1000000)⟩⟩, ⟨.polynomial 21, [98, 83, 60, 89, 11, 57, 65], ⟨257, true, (35671/250000)⟩⟩]
def state24 : List Endpoint := [⟨257, true, (35671/250000)⟩, ⟨57, true, (153371/1000000)⟩, ⟨17, true, (108219/500000)⟩, ⟨69, true, (22621/200000)⟩, ⟨789, true, (118129/1000000)⟩, ⟨168, true, (99789/1000000)⟩, ⟨169, true, (3773/25000)⟩, ⟨259, true, (66503/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 22, [99, 45, 10, 0, 53, 90, 73], ⟨157, true, (66169/500000)⟩⟩, ⟨.polynomial 25, [22, 97, 62, 21, 13, 7, 75], ⟨689, true, (86931/500000)⟩⟩, ⟨.polynomial 93, [52, 53, 29, 15, 101, 86, 77], ⟨178, true, (86787/500000)⟩⟩, ⟨.polynomial 29, [21, 12, 102, 94, 33, 22, 52], ⟨289, true, (12863/62500)⟩⟩, ⟨.polynomial 30, [113, 110, 21], ⟨24, true, (36921/100000)⟩⟩, ⟨.polynomial 75, [111, 67, 49], ⟨14, false, (85551/125000)⟩⟩, ⟨.polynomial 33, [111, 8, 94], ⟨14, true, (201219/500000)⟩⟩, ⟨.polynomial 76, [113, 108, 15], ⟨48, true, (192373/500000)⟩⟩]
def state25 : List Endpoint := [⟨48, true, (192373/500000)⟩, ⟨14, true, (201219/500000)⟩, ⟨14, false, (85551/125000)⟩, ⟨24, true, (36921/100000)⟩, ⟨289, true, (12863/62500)⟩, ⟨178, true, (86787/500000)⟩, ⟨689, true, (86931/500000)⟩, ⟨157, true, (66169/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 36, [109, 11, 6], ⟨89, true, (379967/1000000)⟩⟩, ⟨.polynomial 38, [24, 51, 95], ⟨249, true, (428421/1000000)⟩⟩, ⟨.polynomial 41, [107, 106, 16], ⟨129, true, (8423/25000)⟩⟩, ⟨.polynomial 94, [25, 52, 99], ⟨134, true, (446779/1000000)⟩⟩, ⟨.polynomial 42, [26, 52, 98], ⟨349, true, (352081/1000000)⟩⟩, ⟨.polynomial 44, [101, 26, 10], ⟨148, true, (73391/200000)⟩⟩, ⟨.polynomial 77, [27, 100, 18], ⟨489, true, (31151/100000)⟩⟩, ⟨.polynomial 78, [7, 97], ⟨248, true, (125239/1000000)⟩⟩]
def state26 : List Endpoint := [⟨248, true, (125239/1000000)⟩, ⟨489, true, (31151/100000)⟩, ⟨148, true, (73391/200000)⟩, ⟨349, true, (352081/1000000)⟩, ⟨134, true, (446779/1000000)⟩, ⟨129, true, (8423/25000)⟩, ⟨249, true, (428421/1000000)⟩, ⟨89, true, (379967/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨248, true, (125239/1000000)⟩, ⟨489, true, (31151/100000)⟩, ⟨148, true, (73391/200000)⟩, ⟨349, true, (352081/1000000)⟩, ⟨134, true, (446779/1000000)⟩, ⟨129, true, (8423/25000)⟩, ⟨249, true, (428421/1000000)⟩, ⟨89, true, (379967/1000000)⟩, ⟨48, true, (192373/500000)⟩, ⟨14, true, (201219/500000)⟩, ⟨14, false, (85551/125000)⟩, ⟨24, true, (36921/100000)⟩, ⟨289, true, (12863/62500)⟩, ⟨178, true, (86787/500000)⟩, ⟨689, true, (86931/500000)⟩, ⟨157, true, (66169/500000)⟩, ⟨257, true, (35671/250000)⟩, ⟨57, true, (153371/1000000)⟩, ⟨17, true, (108219/500000)⟩, ⟨69, true, (22621/200000)⟩, ⟨789, true, (118129/1000000)⟩, ⟨168, true, (99789/1000000)⟩, ⟨169, true, (3773/25000)⟩, ⟨259, true, (66503/500000)⟩, ⟨149, true, (64411/500000)⟩, ⟨359, true, (60697/500000)⟩, ⟨138, true, (105567/1000000)⟩, ⟨246, true, (18321/100000)⟩, ⟨234, true, (4887/40000)⟩, ⟨469, true, (347207/1000000)⟩, ⟨146, true, (346943/1000000)⟩, ⟨456, true, (74737/250000)⟩, ⟨125, true, (357007/1000000)⟩, ⟨123, true, (304809/1000000)⟩, ⟨78, true, (170109/500000)⟩, ⟨49, true, (387873/1000000)⟩, ⟨37, true, (352281/1000000)⟩, ⟨34, true, (48841/125000)⟩, ⟨237, true, (147981/1000000)⟩, ⟨379, true, (145739/1000000)⟩, ⟨127, true, (76433/200000)⟩, ⟨146, false, (142539/250000)⟩, ⟨579, true, (9631/100000)⟩, ⟨27, false, (536497/1000000)⟩, ⟨128, true, (289059/1000000)⟩, ⟨16, false, (51813/250000)⟩, ⟨12, false, (249/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 32, 33, 34, 36, 38, 40, 43, 46, 47, 48, 50, 51, 53, 56, 59, 60, 61, 64, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 79, [34, 43], ⟨278, true, (32359/200000)⟩⟩, ⟨.polynomial 46, [10, 61], ⟨15, true, (65499/500000)⟩⟩, ⟨.polynomial 80, [33, 43], ⟨145, true, (132333/1000000)⟩⟩, ⟨.polynomial 81, [0], ⟨134, false, (867667/1000000)⟩⟩, ⟨.polynomial 81, [8], ⟨145, false, (553221/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [68, 83, 24, 96, 41, 43, 44], ⟨367, true, (7233/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [69, 84, 25, 97, 14, 6, 7], ⟨468, true, (199979/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [70, 85, 26, 98, 24, 23, 49], ⟨567, true, (115333/1000000)⟩⟩]
def state27 : List Endpoint := [⟨567, true, (115333/1000000)⟩, ⟨468, true, (199979/1000000)⟩, ⟨367, true, (7233/40000)⟩, ⟨145, false, (553221/1000000)⟩, ⟨134, false, (867667/1000000)⟩, ⟨145, true, (132333/1000000)⟩, ⟨15, true, (65499/500000)⟩, ⟨278, true, (32359/200000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [71, 86, 27, 99, 42, 7, 28], ⟨678, true, (164269/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [70, 3, 93, 98, 7, 85, 24], ⟨156, true, (43169/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [20, 80, 28, 97, 74, 56], ⟨27, false, (134079/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [21, 81, 29, 98, 22, 92], ⟨247, true, (144473/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [22, 82, 30, 99, 49, 16], ⟨347, true, (113803/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [23, 83, 31, 100, 21, 15], ⟨478, true, (1596/15625)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [73, 35, 97, 99, 107, 47, 96], ⟨236, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [71, 45, 94, 42, 97, 92, 41], ⟨368, true, (47813/500000)⟩⟩]
def state28 : List Endpoint := [⟨368, true, (47813/500000)⟩, ⟨236, true, (2979/25000)⟩, ⟨478, true, (1596/15625)⟩, ⟨347, true, (113803/1000000)⟩, ⟨247, true, (144473/1000000)⟩, ⟨27, false, (134079/250000)⟩, ⟨156, true, (43169/250000)⟩, ⟨678, true, (164269/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [72, 46, 95, 43, 39, 87, 83], ⟨569, true, (21767/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [73, 87, 57, 5, 40, 88, 84], ⟨579, true, (24311/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [70, 40, 96, 97, 46, 22, 21], ⟨346, true, (212689/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [71, 41, 97, 98, 75, 43], ⟨146, false, (284661/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [70, 86, 6, 92, 55, 106, 27], ⟨79, true, (208079/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,1, true⟩, [71, 87, 7, 93, 102, 53, 65], ⟨127, true, (383911/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [72, 88, 8, 94, 28, 45, 34], ⟨279, true, (102917/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [73, 89, 9, 95, 27, 99, 49], ⟨137, true, (122571/500000)⟩⟩]
def state29 : List Endpoint := [⟨137, true, (122571/500000)⟩, ⟨279, true, (102917/500000)⟩, ⟨127, true, (383911/1000000)⟩, ⟨79, true, (208079/1000000)⟩, ⟨146, false, (284661/500000)⟩, ⟨346, true, (212689/1000000)⟩, ⟨579, true, (24311/250000)⟩, ⟨569, true, (21767/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [74, 90, 10, 96, 27, 49, 97], ⟨379, true, (15041/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [75, 91, 11, 97, 55, 15, 46], ⟨167, true, (82253/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [76, 92, 12, 98, 55, 9, 40], ⟨679, true, (168843/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [7, 1, 96, 97, 55, 60, 12], ⟨237, true, (150357/1000000)⟩⟩, ⟨.polynomial 83, [117, 116, 9], ⟨34, true, (398689/1000000)⟩⟩, ⟨.polynomial 55, [118, 113, 23], ⟨37, true, (14673/40000)⟩⟩, ⟨.polynomial 57, [118, 113, 23], ⟨48, true, (385979/1000000)⟩⟩, ⟨.polynomial 58, [118, 10, 99], ⟨49, true, (394079/1000000)⟩⟩]
def state30 : List Endpoint := [⟨49, true, (394079/1000000)⟩, ⟨48, true, (385979/1000000)⟩, ⟨37, true, (14673/40000)⟩, ⟨34, true, (398689/1000000)⟩, ⟨237, true, (150357/1000000)⟩, ⟨679, true, (168843/1000000)⟩, ⟨167, true, (82253/500000)⟩, ⟨379, true, (15041/100000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨49, true, (394079/1000000)⟩, ⟨48, true, (385979/1000000)⟩, ⟨37, true, (14673/40000)⟩, ⟨34, true, (398689/1000000)⟩, ⟨237, true, (150357/1000000)⟩, ⟨679, true, (168843/1000000)⟩, ⟨167, true, (82253/500000)⟩, ⟨379, true, (15041/100000)⟩, ⟨137, true, (122571/500000)⟩, ⟨279, true, (102917/500000)⟩, ⟨127, true, (383911/1000000)⟩, ⟨146, false, (284661/500000)⟩, ⟨579, true, (24311/250000)⟩, ⟨368, true, (47813/500000)⟩, ⟨236, true, (2979/25000)⟩, ⟨478, true, (1596/15625)⟩, ⟨347, true, (113803/1000000)⟩, ⟨247, true, (144473/1000000)⟩, ⟨27, false, (134079/250000)⟩, ⟨156, true, (43169/250000)⟩, ⟨678, true, (164269/1000000)⟩, ⟨567, true, (115333/1000000)⟩, ⟨145, false, (553221/1000000)⟩, ⟨134, false, (867667/1000000)⟩, ⟨145, true, (132333/1000000)⟩, ⟨278, true, (32359/200000)⟩, ⟨248, true, (125239/1000000)⟩, ⟨129, true, (8423/25000)⟩, ⟨89, true, (379967/1000000)⟩, ⟨14, true, (201219/500000)⟩, ⟨14, false, (85551/125000)⟩, ⟨178, true, (86787/500000)⟩, ⟨157, true, (66169/500000)⟩, ⟨789, true, (118129/1000000)⟩, ⟨168, true, (99789/1000000)⟩, ⟨128, true, (289059/1000000)⟩, ⟨16, false, (51813/250000)⟩, ⟨12, false, (249/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 31, 32, 37, 39, 41, 42, 45, 47, 52, 53, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 59, [75, 74, 20], ⟨78, true, (350269/1000000)⟩⟩, ⟨.polynomial 60, [15, 71, 66], ⟨123, true, (7629/25000)⟩⟩, ⟨.polynomial 61, [19, 11, 61], ⟨249, true, (443307/1000000)⟩⟩, ⟨.polynomial 62, [74, 73, 22], ⟨125, true, (89669/250000)⟩⟩, ⟨.polynomial 64, [20, 70, 67], ⟨345, true, (299803/1000000)⟩⟩, ⟨.polynomial 85, [21, 13, 66], ⟨134, true, (90389/200000)⟩⟩, ⟨.polynomial 66, [69, 66, 27], ⟨456, true, (301333/1000000)⟩⟩, ⟨.polynomial 67, [68, 67, 13], ⟨146, true, (175253/500000)⟩⟩]
def state31 : List Endpoint := [⟨146, true, (175253/500000)⟩, ⟨456, true, (301333/1000000)⟩, ⟨134, true, (90389/200000)⟩, ⟨345, true, (299803/1000000)⟩, ⟨125, true, (89669/250000)⟩, ⟨249, true, (443307/1000000)⟩, ⟨123, true, (7629/25000)⟩, ⟨78, true, (350269/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 87, [69, 23, 39], ⟨148, true, (184359/500000)⟩⟩, ⟨.polynomial 68, [69, 68, 14], ⟨469, true, (354843/1000000)⟩⟩, ⟨.polynomial 88, [25, 69, 43], ⟨489, true, (313273/1000000)⟩⟩, ⟨.polynomial 0, [9, 37, 84, 83, 55], ⟨234, true, (61399/500000)⟩⟩, ⟨.polynomial 1, [84, 81, 9, 82, 55], ⟨246, true, (37129/200000)⟩⟩, ⟨.polynomial 4, [11, 81, 86, 7, 62], ⟨138, true, (26671/250000)⟩⟩, ⟨.polynomial 89, [17, 75, 92, 8, 44], ⟨347, true, (115587/1000000)⟩⟩, ⟨.polynomial 90, [93, 6, 16, 76, 45], ⟨478, true, (102551/1000000)⟩⟩]
def state32 : List Endpoint := [⟨478, true, (102551/1000000)⟩, ⟨347, true, (115587/1000000)⟩, ⟨138, true, (26671/250000)⟩, ⟨246, true, (37129/200000)⟩, ⟨234, true, (61399/500000)⟩, ⟨489, true, (313273/1000000)⟩, ⟨469, true, (354843/1000000)⟩, ⟨148, true, (184359/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 6, [4, 7, 88, 84, 39], ⟨248, true, (126569/1000000)⟩⟩, ⟨.polynomial 8, [12, 75, 84, 79, 39], ⟨359, true, (123931/1000000)⟩⟩, ⟨.polynomial 9, [90, 76, 45, 42, 63], ⟨149, true, (8183/62500)⟩⟩, ⟨.polynomial 10, [54, 0, 46, 10, 66], ⟨189, true, (11557/62500)⟩⟩, ⟨.polynomial 71, [99, 54, 94, 12, 56], ⟨468, true, (10103/50000)⟩⟩, ⟨.polynomial 11, [18, 79, 48, 83, 60], ⟨259, true, (4271/31250)⟩⟩, ⟨.polynomial 13, [92, 22, 91, 51, 49, 101, 77], ⟨169, true, (152767/1000000)⟩⟩, ⟨.polynomial 72, [88, 24, 36, 52, 9, 102, 76], ⟨168, true, (12587/125000)⟩⟩]
def state33 : List Endpoint := [⟨168, true, (12587/125000)⟩, ⟨169, true, (152767/1000000)⟩, ⟨259, true, (4271/31250)⟩, ⟨468, true, (10103/50000)⟩, ⟨189, true, (11557/62500)⟩, ⟨149, true, (8183/62500)⟩, ⟨359, true, (123931/1000000)⟩, ⟨248, true, (126569/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 73, [81, 24, 80, 102, 36, 25, 75], ⟨789, true, (120047/1000000)⟩⟩, ⟨.polynomial 74, [104, 52, 15, 108, 25, 95, 72], ⟨69, true, (28803/250000)⟩⟩, ⟨.polynomial 15, [55, 92, 87, 107, 104, 93, 68], ⟨17, true, (216683/1000000)⟩⟩, ⟨.polynomial 92, [28, 39, 55, 90, 27, 84, 65], ⟨57, true, (78589/500000)⟩⟩, ⟨.polynomial 21, [100, 85, 63, 91, 11, 60, 68], ⟨257, true, (7183/50000)⟩⟩, ⟨.polynomial 22, [101, 41, 10, 0, 56, 92, 75], ⟨157, true, (26841/200000)⟩⟩, ⟨.polynomial 25, [21, 99, 65, 20, 13, 7, 77], ⟨689, true, (89103/500000)⟩⟩, ⟨.polynomial 93, [55, 56, 27, 15, 103, 88, 79], ⟨178, true, (177877/1000000)⟩⟩]
def state34 : List Endpoint := [⟨178, true, (177877/1000000)⟩, ⟨689, true, (89103/500000)⟩, ⟨157, true, (26841/200000)⟩, ⟨257, true, (7183/50000)⟩, ⟨57, true, (78589/500000)⟩, ⟨17, true, (216683/1000000)⟩, ⟨69, true, (28803/250000)⟩, ⟨789, true, (120047/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 29, [20, 12, 104, 96, 30, 21, 55], ⟨289, true, (105367/500000)⟩⟩, ⟨.polynomial 30, [115, 112, 20], ⟨24, true, (74329/200000)⟩⟩, ⟨.polynomial 75, [113, 70, 45], ⟨14, false, (341787/500000)⟩⟩, ⟨.polynomial 33, [113, 8, 96], ⟨14, true, (402683/1000000)⟩⟩, ⟨.polynomial 76, [115, 110, 15], ⟨48, true, (19403/50000)⟩⟩, ⟨.polynomial 36, [111, 11, 6], ⟨89, true, (193209/500000)⟩⟩, ⟨.polynomial 41, [108, 107, 15], ⟨129, true, (338767/1000000)⟩⟩, ⟨.polynomial 94, [24, 47, 100], ⟨134, true, (453729/1000000)⟩⟩]
def state35 : List Endpoint := [⟨134, true, (453729/1000000)⟩, ⟨129, true, (338767/1000000)⟩, ⟨89, true, (193209/500000)⟩, ⟨48, true, (19403/50000)⟩, ⟨14, true, (402683/1000000)⟩, ⟨14, false, (341787/500000)⟩, ⟨24, true, (74329/200000)⟩, ⟨289, true, (105367/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨134, true, (453729/1000000)⟩, ⟨129, true, (338767/1000000)⟩, ⟨89, true, (193209/500000)⟩, ⟨48, true, (19403/50000)⟩, ⟨14, true, (402683/1000000)⟩, ⟨14, false, (341787/500000)⟩, ⟨24, true, (74329/200000)⟩, ⟨289, true, (105367/500000)⟩, ⟨178, true, (177877/1000000)⟩, ⟨689, true, (89103/500000)⟩, ⟨157, true, (26841/200000)⟩, ⟨257, true, (7183/50000)⟩, ⟨57, true, (78589/500000)⟩, ⟨17, true, (216683/1000000)⟩, ⟨69, true, (28803/250000)⟩, ⟨789, true, (120047/1000000)⟩, ⟨168, true, (12587/125000)⟩, ⟨169, true, (152767/1000000)⟩, ⟨259, true, (4271/31250)⟩, ⟨149, true, (8183/62500)⟩, ⟨359, true, (123931/1000000)⟩, ⟨248, true, (126569/1000000)⟩, ⟨478, true, (102551/1000000)⟩, ⟨347, true, (115587/1000000)⟩, ⟨138, true, (26671/250000)⟩, ⟨246, true, (37129/200000)⟩, ⟨234, true, (61399/500000)⟩, ⟨469, true, (354843/1000000)⟩, ⟨146, true, (175253/500000)⟩, ⟨456, true, (301333/1000000)⟩, ⟨125, true, (89669/250000)⟩, ⟨249, true, (443307/1000000)⟩, ⟨123, true, (7629/25000)⟩, ⟨78, true, (350269/1000000)⟩, ⟨49, true, (394079/1000000)⟩, ⟨37, true, (14673/40000)⟩, ⟨34, true, (398689/1000000)⟩, ⟨237, true, (150357/1000000)⟩, ⟨379, true, (15041/100000)⟩, ⟨127, true, (383911/1000000)⟩, ⟨146, false, (284661/500000)⟩, ⟨579, true, (24311/250000)⟩, ⟨27, false, (134079/250000)⟩, ⟨128, true, (289059/1000000)⟩, ⟨16, false, (51813/250000)⟩, ⟨12, false, (249/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 33, 36, 37, 38, 39, 40, 42, 43, 44, 47, 50, 51, 52, 58, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 42, [23, 38, 67], ⟨349, true, (358997/1000000)⟩⟩, ⟨.polynomial 44, [70, 23, 9], ⟨148, true, (93357/250000)⟩⟩, ⟨.polynomial 77, [24, 69, 17], ⟨489, true, (157799/500000)⟩⟩, ⟨.polynomial 79, [36, 45], ⟨278, true, (166637/1000000)⟩⟩, ⟨.polynomial 46, [8, 63], ⟨15, true, (65539/500000)⟩⟩, ⟨.polynomial 80, [34, 45], ⟨145, true, (66817/500000)⟩⟩, ⟨.polynomial 81, [0], ⟨134, false, (433183/500000)⟩⟩, ⟨.polynomial 81, [7], ⟨145, false, (546271/1000000)⟩⟩]
def state36 : List Endpoint := [⟨145, false, (546271/1000000)⟩, ⟨134, false, (433183/500000)⟩, ⟨145, true, (66817/500000)⟩, ⟨15, true, (65539/500000)⟩, ⟨278, true, (166637/1000000)⟩, ⟨489, true, (157799/500000)⟩, ⟨148, true, (93357/250000)⟩, ⟨349, true, (358997/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [70, 85, 22, 98, 43, 45, 46], ⟨367, true, (186659/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [71, 86, 23, 99, 12, 30, 6], ⟨468, true, (25263/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [72, 87, 24, 100, 22, 21, 51], ⟨567, true, (116933/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [73, 88, 25, 101, 44, 7, 26], ⟨678, true, (168323/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [72, 3, 95, 100, 7, 87, 22], ⟨156, true, (172987/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [18, 82, 26, 99, 76, 58], ⟨27, false, (8377/15625)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [19, 83, 27, 100, 20, 94], ⟨247, true, (7249/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [20, 84, 28, 101, 51, 15], ⟨347, true, (115971/1000000)⟩⟩]
def state37 : List Endpoint := [⟨347, true, (115971/1000000)⟩, ⟨247, true, (7249/50000)⟩, ⟨27, false, (8377/15625)⟩, ⟨156, true, (172987/1000000)⟩, ⟨678, true, (168323/1000000)⟩, ⟨567, true, (116933/1000000)⟩, ⟨468, true, (25263/125000)⟩, ⟨367, true, (186659/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [21, 85, 29, 102, 19, 14], ⟨478, true, (259/2500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [75, 33, 99, 101, 109, 49, 98], ⟨236, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [73, 46, 96, 43, 99, 94, 42], ⟨368, true, (47949/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [74, 47, 97, 44, 37, 89, 85], ⟨569, true, (1726/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [75, 89, 59, 5, 38, 90, 86], ⟨579, true, (97633/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [72, 38, 98, 99, 47, 21, 20], ⟨346, true, (53843/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [73, 39, 99, 100, 77, 41], ⟨146, false, (284489/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [72, 88, 6, 94, 57, 108, 25], ⟨79, true, (210583/1000000)⟩⟩]
def state38 : List Endpoint := [⟨79, true, (210583/1000000)⟩, ⟨146, false, (284489/500000)⟩, ⟨346, true, (53843/250000)⟩, ⟨579, true, (97633/1000000)⟩, ⟨569, true, (1726/15625)⟩, ⟨368, true, (47949/500000)⟩, ⟨236, true, (119203/1000000)⟩, ⟨478, true, (259/2500)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 2,1, true⟩, [73, 89, 7, 95, 104, 54, 67], ⟨127, true, (384489/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [74, 90, 8, 96, 56, 43, 32], ⟨279, true, (3312/15625)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [75, 91, 9, 97, 26, 101, 50], ⟨137, true, (49639/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [76, 92, 10, 98, 26, 47, 99], ⟨379, true, (6097/40000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [77, 93, 11, 99, 56, 15, 44], ⟨167, true, (10377/62500)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [78, 94, 12, 100, 56, 9, 38], ⟨679, true, (172197/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, false⟩, [7, 1, 98, 99, 35, 74], ⟨17, false, (123497/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [8, 2, 99, 100, 57, 63, 13], ⟨237, true, (75323/500000)⟩⟩]
def state39 : List Endpoint := [⟨237, true, (75323/500000)⟩, ⟨17, false, (123497/250000)⟩, ⟨679, true, (172197/1000000)⟩, ⟨167, true, (10377/62500)⟩, ⟨379, true, (6097/40000)⟩, ⟨137, true, (49639/200000)⟩, ⟨279, true, (3312/15625)⟩, ⟨127, true, (384489/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨237, true, (75323/500000)⟩, ⟨17, false, (123497/250000)⟩, ⟨679, true, (172197/1000000)⟩, ⟨167, true, (10377/62500)⟩, ⟨379, true, (6097/40000)⟩, ⟨137, true, (49639/200000)⟩, ⟨279, true, (3312/15625)⟩, ⟨127, true, (384489/1000000)⟩, ⟨79, true, (210583/1000000)⟩, ⟨146, false, (284489/500000)⟩, ⟨346, true, (53843/250000)⟩, ⟨579, true, (97633/1000000)⟩, ⟨368, true, (47949/500000)⟩, ⟨236, true, (119203/1000000)⟩, ⟨478, true, (259/2500)⟩, ⟨347, true, (115971/1000000)⟩, ⟨247, true, (7249/50000)⟩, ⟨27, false, (8377/15625)⟩, ⟨156, true, (172987/1000000)⟩, ⟨678, true, (168323/1000000)⟩, ⟨567, true, (116933/1000000)⟩, ⟨468, true, (25263/125000)⟩, ⟨367, true, (186659/1000000)⟩, ⟨145, false, (546271/1000000)⟩, ⟨134, false, (433183/500000)⟩, ⟨145, true, (66817/500000)⟩, ⟨278, true, (166637/1000000)⟩, ⟨129, true, (338767/1000000)⟩, ⟨89, true, (193209/500000)⟩, ⟨14, true, (402683/1000000)⟩, ⟨14, false, (341787/500000)⟩, ⟨178, true, (177877/1000000)⟩, ⟨157, true, (26841/200000)⟩, ⟨789, true, (120047/1000000)⟩, ⟨168, true, (12587/125000)⟩, ⟨248, true, (126569/1000000)⟩, ⟨128, true, (289059/1000000)⟩, ⟨16, false, (51813/250000)⟩, ⟨12, false, (249/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 33, 34, 36, 37, 40, 42, 47, 48, 53, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,1, false⟩, [9, 3, 61, 62, 24, 66], ⟨137, false, (567949/1000000)⟩⟩, ⟨.polynomial 83, [82, 81, 11], ⟨34, true, (100343/250000)⟩⟩, ⟨.polynomial 55, [83, 78, 24], ⟨37, true, (372659/1000000)⟩⟩, ⟨.polynomial 57, [83, 78, 24], ⟨48, true, (48513/125000)⟩⟩, ⟨.polynomial 58, [83, 12, 64], ⟨49, true, (396583/1000000)⟩⟩, ⟨.polynomial 59, [81, 80, 24], ⟨78, true, (354323/1000000)⟩⟩, ⟨.polynomial 60, [19, 77, 72], ⟨123, true, (305203/1000000)⟩⟩, ⟨.polynomial 61, [23, 13, 67], ⟨249, true, (112487/250000)⟩⟩]
def state40 : List Endpoint := [⟨249, true, (112487/250000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨78, true, (354323/1000000)⟩, ⟨49, true, (396583/1000000)⟩, ⟨48, true, (48513/125000)⟩, ⟨37, true, (372659/1000000)⟩, ⟨34, true, (100343/250000)⟩, ⟨137, false, (567949/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 62, [80, 79, 26], ⟨125, true, (358987/1000000)⟩⟩, ⟨.polynomial 64, [24, 76, 73], ⟨345, true, (301971/1000000)⟩⟩, ⟨.polynomial 85, [25, 15, 72], ⟨134, true, (228583/500000)⟩⟩, ⟨.polynomial 66, [75, 72, 31], ⟨456, true, (302933/1000000)⟩⟩, ⟨.polynomial 86, [76, 26, 70], ⟨458, true, (181/625)⟩⟩, ⟨.polynomial 67, [75, 74, 16], ⟨146, true, (11001/31250)⟩⟩, ⟨.polynomial 87, [76, 28, 45], ⟨148, true, (374477/1000000)⟩⟩, ⟨.polynomial 68, [76, 75, 17], ⟨469, true, (358197/1000000)⟩⟩]
def state41 : List Endpoint := [⟨469, true, (358197/1000000)⟩, ⟨148, true, (374477/1000000)⟩, ⟨146, true, (11001/31250)⟩, ⟨458, true, (181/625)⟩, ⟨456, true, (302933/1000000)⟩, ⟨134, true, (228583/500000)⟩, ⟨345, true, (301971/1000000)⟩, ⟨125, true, (358987/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 88, [30, 76, 49], ⟨489, true, (316647/1000000)⟩⟩, ⟨.polynomial 0, [10, 52, 91, 90, 62], ⟨234, true, (12329/100000)⟩⟩, ⟨.polynomial 1, [91, 88, 10, 89, 62], ⟨246, true, (186729/1000000)⟩⟩, ⟨.polynomial 4, [12, 88, 93, 8, 69], ⟨138, true, (53713/500000)⟩⟩, ⟨.polynomial 90, [99, 5, 16, 82, 50], ⟨478, true, (25937/250000)⟩⟩, ⟨.polynomial 6, [3, 6, 94, 90, 45], ⟨248, true, (31947/250000)⟩⟩, ⟨.polynomial 8, [12, 81, 90, 85, 45], ⟨359, true, (125877/1000000)⟩⟩, ⟨.polynomial 9, [96, 82, 50, 48, 69], ⟨149, true, (527/4000)⟩⟩]
def state42 : List Endpoint := [⟨149, true, (527/4000)⟩, ⟨359, true, (125877/1000000)⟩, ⟨248, true, (31947/250000)⟩, ⟨478, true, (25937/250000)⟩, ⟨138, true, (53713/500000)⟩, ⟨246, true, (186729/1000000)⟩, ⟨234, true, (12329/100000)⟩, ⟨489, true, (316647/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 10, [60, 0, 51, 9, 72], ⟨189, true, (94093/500000)⟩⟩, ⟨.polynomial 71, [105, 59, 100, 11, 62], ⟨468, true, (12697/62500)⟩⟩, ⟨.polynomial 95, [23, 88, 105, 31, 27], ⟨347, true, (29221/250000)⟩⟩, ⟨.polynomial 11, [19, 86, 54, 90, 67], ⟨259, true, (138159/1000000)⟩⟩, ⟨.polynomial 13, [99, 23, 98, 57, 55, 108, 84], ⟨169, true, (153387/1000000)⟩⟩, ⟨.polynomial 72, [95, 25, 41, 58, 9, 109, 83], ⟨168, true, (101173/1000000)⟩⟩, ⟨.polynomial 73, [88, 25, 87, 109, 41, 26, 82], ⟨789, true, (60451/500000)⟩⟩, ⟨.polynomial 96, [99, 107, 63, 112, 98, 108, 30], ⟨56, true, (10883/100000)⟩⟩]
def state43 : List Endpoint := [⟨56, true, (10883/100000)⟩, ⟨789, true, (60451/500000)⟩, ⟨168, true, (101173/1000000)⟩, ⟨169, true, (153387/1000000)⟩, ⟨259, true, (138159/1000000)⟩, ⟨347, true, (29221/250000)⟩, ⟨468, true, (12697/62500)⟩, ⟨189, true, (94093/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 74, [112, 59, 16, 116, 27, 103, 80], ⟨69, true, (11603/100000)⟩⟩, ⟨.polynomial 15, [62, 100, 95, 115, 112, 101, 76], ⟨17, true, (216723/1000000)⟩⟩, ⟨.polynomial 97, [22, 14, 8, 102, 21, 100, 58], ⟨568, true, (85609/500000)⟩⟩, ⟨.polynomial 92, [31, 46, 63, 99, 30, 93, 74], ⟨57, true, (158887/1000000)⟩⟩, ⟨.polynomial 21, [109, 94, 72, 100, 14, 68, 77], ⟨257, true, (144191/1000000)⟩⟩, ⟨.polynomial 22, [110, 48, 13, 0, 64, 101, 84], ⟨157, true, (134923/1000000)⟩⟩, ⟨.polynomial 25, [23, 108, 74, 22, 16, 9, 86], ⟨689, true, (90113/500000)⟩⟩, ⟨.polynomial 93, [64, 65, 30, 18, 112, 97, 88], ⟨178, true, (179789/1000000)⟩⟩]
def state44 : List Endpoint := [⟨178, true, (179789/1000000)⟩, ⟨689, true, (90113/500000)⟩, ⟨157, true, (134923/1000000)⟩, ⟨257, true, (144191/1000000)⟩, ⟨57, true, (158887/1000000)⟩, ⟨568, true, (85609/500000)⟩, ⟨17, true, (216723/1000000)⟩, ⟨69, true, (11603/100000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨178, true, (179789/1000000)⟩, ⟨689, true, (90113/500000)⟩, ⟨157, true, (134923/1000000)⟩, ⟨257, true, (144191/1000000)⟩, ⟨57, true, (158887/1000000)⟩, ⟨568, true, (85609/500000)⟩, ⟨17, true, (216723/1000000)⟩, ⟨69, true, (11603/100000)⟩, ⟨56, true, (10883/100000)⟩, ⟨789, true, (60451/500000)⟩, ⟨168, true, (101173/1000000)⟩, ⟨169, true, (153387/1000000)⟩, ⟨259, true, (138159/1000000)⟩, ⟨347, true, (29221/250000)⟩, ⟨468, true, (12697/62500)⟩, ⟨189, true, (94093/500000)⟩, ⟨149, true, (527/4000)⟩, ⟨359, true, (125877/1000000)⟩, ⟨248, true, (31947/250000)⟩, ⟨478, true, (25937/250000)⟩, ⟨138, true, (53713/500000)⟩, ⟨246, true, (186729/1000000)⟩, ⟨234, true, (12329/100000)⟩, ⟨489, true, (316647/1000000)⟩, ⟨469, true, (358197/1000000)⟩, ⟨146, true, (11001/31250)⟩, ⟨456, true, (302933/1000000)⟩, ⟨125, true, (358987/1000000)⟩, ⟨249, true, (112487/250000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨78, true, (354323/1000000)⟩, ⟨49, true, (396583/1000000)⟩, ⟨37, true, (372659/1000000)⟩, ⟨34, true, (100343/250000)⟩, ⟨237, true, (75323/500000)⟩, ⟨379, true, (6097/40000)⟩, ⟨137, true, (49639/200000)⟩, ⟨127, true, (384489/1000000)⟩, ⟨146, false, (284489/500000)⟩, ⟨579, true, (97633/1000000)⟩, ⟨27, false, (8377/15625)⟩, ⟨134, false, (433183/500000)⟩, ⟨128, true, (289059/1000000)⟩, ⟨16, false, (51813/250000)⟩, ⟨12, false, (249/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 31, 32, 33, 34, 35, 37, 38, 40, 44, 45, 47, 49, 51, 57, 64, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 29, [22, 15, 78, 70, 29, 23, 41], ⟨289, true, (8513/40000)⟩⟩, ⟨.polynomial 30, [89, 86, 22], ⟨24, true, (372729/1000000)⟩⟩, ⟨.polynomial 75, [87, 45, 40], ⟨14, false, (68323/100000)⟩⟩, ⟨.polynomial 33, [87, 9, 70], ⟨14, true, (402723/1000000)⟩⟩, ⟨.polynomial 76, [89, 84, 18], ⟨48, true, (12161/31250)⟩⟩, ⟨.polynomial 98, [13, 85, 10], ⟨58, true, (46631/125000)⟩⟩, ⟨.polynomial 36, [86, 13, 7], ⟨89, true, (48657/125000)⟩⟩, ⟨.polynomial 41, [83, 82, 18], ⟨129, true, (339387/1000000)⟩⟩]
def state45 : List Endpoint := [⟨129, true, (339387/1000000)⟩, ⟨89, true, (48657/125000)⟩, ⟨58, true, (46631/125000)⟩, ⟨48, true, (12161/31250)⟩, ⟨14, true, (402723/1000000)⟩, ⟨14, false, (68323/100000)⟩, ⟨24, true, (372729/1000000)⟩, ⟨289, true, (8513/40000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 94, [21, 44, 75], ⟨134, true, (458079/1000000)⟩⟩, ⟨.polynomial 42, [22, 44, 74], ⟨349, true, (362309/1000000)⟩⟩, ⟨.polynomial 44, [77, 29, 10], ⟨148, true, (376537/1000000)⟩⟩, ⟨.polynomial 77, [30, 76, 20], ⟨489, true, (6353/20000)⟩⟩, ⟨.polynomial 79, [42, 52], ⟨278, true, (168631/1000000)⟩⟩, ⟨.polynomial 46, [9, 71], ⟨15, true, (131091/1000000)⟩⟩, ⟨.polynomial 80, [40, 52], ⟨145, true, (26889/200000)⟩⟩, ⟨.polynomial 81, [0], ⟨134, false, (173111/200000)⟩⟩]
def state46 : List Endpoint := [⟨134, false, (173111/200000)⟩, ⟨145, true, (26889/200000)⟩, ⟨15, true, (131091/1000000)⟩, ⟨278, true, (168631/1000000)⟩, ⟨489, true, (6353/20000)⟩, ⟨148, true, (376537/1000000)⟩, ⟨349, true, (362309/1000000)⟩, ⟨134, true, (458079/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 81, [7], ⟨145, false, (541921/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [78, 92, 24, 105, 49, 51, 52], ⟨367, true, (188167/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [79, 93, 25, 106, 13, 36, 6], ⟨468, true, (101721/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [80, 94, 26, 107, 23, 22, 58], ⟨567, true, (58821/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [81, 95, 27, 108, 50, 7, 29], ⟨678, true, (85011/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [80, 3, 102, 107, 7, 94, 23], ⟨156, true, (86547/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [19, 89, 28, 106, 84, 66], ⟨27, false, (536051/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,5, false⟩, [20, 90, 29, 107, 81, 9], ⟨57, false, (242157/500000)⟩⟩]
def state47 : List Endpoint := [⟨57, false, (242157/500000)⟩, ⟨27, false, (536051/1000000)⟩, ⟨156, true, (86547/500000)⟩, ⟨678, true, (85011/500000)⟩, ⟨567, true, (58821/500000)⟩, ⟨468, true, (101721/500000)⟩, ⟨367, true, (188167/1000000)⟩, ⟨145, false, (541921/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [21, 91, 30, 108, 22, 102], ⟨247, true, (145201/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [22, 92, 31, 109, 58, 16], ⟨347, true, (58493/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [23, 93, 32, 110, 21, 15], ⟨478, true, (3257/31250)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [84, 37, 107, 109, 117, 56, 106], ⟨236, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [82, 53, 104, 49, 107, 102, 48], ⟨368, true, (96073/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [83, 54, 105, 50, 41, 97, 93], ⟨569, true, (111137/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [84, 97, 67, 5, 42, 98, 94], ⟨579, true, (97791/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [81, 42, 106, 107, 85, 47], ⟨146, false, (142211/250000)⟩⟩]
def state48 : List Endpoint := [⟨146, false, (142211/250000)⟩, ⟨579, true, (97791/1000000)⟩, ⟨569, true, (111137/1000000)⟩, ⟨368, true, (96073/1000000)⟩, ⟨236, true, (14901/125000)⟩, ⟨478, true, (3257/31250)⟩, ⟨347, true, (58493/500000)⟩, ⟨247, true, (145201/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [80, 95, 5, 101, 63, 115, 25], ⟨79, true, (211639/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,1, true⟩, [81, 96, 6, 102, 111, 60, 75], ⟨127, true, (7693/20000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [82, 97, 7, 103, 62, 46, 33], ⟨279, true, (107297/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [83, 98, 8, 104, 26, 108, 55], ⟨137, true, (9997/40000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [84, 99, 9, 105, 26, 53, 106], ⟨379, true, (9597/62500)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [85, 100, 10, 106, 62, 15, 47], ⟨167, true, (166731/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [86, 101, 11, 107, 62, 8, 39], ⟨679, true, (86833/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, false⟩, [7, 1, 105, 106, 36, 82], ⟨17, false, (30857/62500)⟩⟩]
def state49 : List Endpoint := [⟨17, false, (30857/62500)⟩, ⟨679, true, (86833/500000)⟩, ⟨167, true, (166731/1000000)⟩, ⟨379, true, (9597/62500)⟩, ⟨137, true, (9997/40000)⟩, ⟨279, true, (107297/500000)⟩, ⟨127, true, (7693/20000)⟩, ⟨79, true, (211639/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨17, false, (30857/62500)⟩, ⟨679, true, (86833/500000)⟩, ⟨167, true, (166731/1000000)⟩, ⟨379, true, (9597/62500)⟩, ⟨137, true, (9997/40000)⟩, ⟨279, true, (107297/500000)⟩, ⟨127, true, (7693/20000)⟩, ⟨79, true, (211639/1000000)⟩, ⟨146, false, (142211/250000)⟩, ⟨579, true, (97791/1000000)⟩, ⟨368, true, (96073/1000000)⟩, ⟨236, true, (14901/125000)⟩, ⟨478, true, (3257/31250)⟩, ⟨347, true, (58493/500000)⟩, ⟨247, true, (145201/1000000)⟩, ⟨57, false, (242157/500000)⟩, ⟨27, false, (536051/1000000)⟩, ⟨156, true, (86547/500000)⟩, ⟨678, true, (85011/500000)⟩, ⟨567, true, (58821/500000)⟩, ⟨468, true, (101721/500000)⟩, ⟨367, true, (188167/1000000)⟩, ⟨145, false, (541921/1000000)⟩, ⟨134, false, (173111/200000)⟩, ⟨145, true, (26889/200000)⟩, ⟨278, true, (168631/1000000)⟩, ⟨129, true, (339387/1000000)⟩, ⟨89, true, (48657/125000)⟩, ⟨58, true, (46631/125000)⟩, ⟨14, true, (402723/1000000)⟩, ⟨14, false, (68323/100000)⟩, ⟨178, true, (179789/1000000)⟩, ⟨157, true, (134923/1000000)⟩, ⟨789, true, (60451/500000)⟩, ⟨168, true, (101173/1000000)⟩, ⟨248, true, (31947/250000)⟩, ⟨234, true, (12329/100000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨128, true, (289059/1000000)⟩, ⟨16, false, (51813/250000)⟩, ⟨12, false, (249/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 32, 33, 34, 36, 37, 40, 42, 49, 50, 58, 62, 69, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [8, 2, 62, 63, 36, 37, 11], ⟨237, true, (37703/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, false⟩, [9, 3, 63, 64, 24, 68], ⟨137, false, (567333/1000000)⟩⟩, ⟨.polynomial 55, [84, 79, 23], ⟨37, true, (374167/1000000)⟩⟩, ⟨.polynomial 57, [84, 79, 23], ⟨48, true, (194721/500000)⟩⟩, ⟨.polynomial 58, [84, 11, 65], ⟨49, true, (397639/1000000)⟩⟩, ⟨.polynomial 59, [82, 81, 23], ⟨78, true, (178011/500000)⟩⟩, ⟨.polynomial 60, [17, 78, 73], ⟨123, true, (38151/125000)⟩⟩, ⟨.polynomial 61, [21, 12, 68], ⟨249, true, (90559/200000)⟩⟩]
def state50 : List Endpoint := [⟨249, true, (90559/200000)⟩, ⟨123, true, (38151/125000)⟩, ⟨78, true, (178011/500000)⟩, ⟨49, true, (397639/1000000)⟩, ⟨48, true, (194721/500000)⟩, ⟨37, true, (374167/1000000)⟩, ⟨137, false, (567333/1000000)⟩, ⟨237, true, (37703/250000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 62, [81, 80, 25], ⟨125, true, (179547/500000)⟩⟩, ⟨.polynomial 64, [22, 77, 74], ⟨345, true, (151493/500000)⟩⟩, ⟨.polynomial 85, [23, 14, 73], ⟨134, true, (459911/1000000)⟩⟩, ⟨.polynomial 66, [76, 73, 30], ⟨456, true, (151821/500000)⟩⟩, ⟨.polynomial 86, [77, 24, 71], ⟨458, true, (18139/62500)⟩⟩, ⟨.polynomial 67, [76, 75, 15], ⟨146, true, (352731/1000000)⟩⟩, ⟨.polynomial 87, [77, 26, 45], ⟨148, true, (377013/1000000)⟩⟩, ⟨.polynomial 68, [77, 76, 16], ⟨469, true, (179833/500000)⟩⟩]
def state51 : List Endpoint := [⟨469, true, (179833/500000)⟩, ⟨148, true, (377013/1000000)⟩, ⟨146, true, (352731/1000000)⟩, ⟨458, true, (18139/62500)⟩, ⟨456, true, (151821/500000)⟩, ⟨134, true, (459911/1000000)⟩, ⟨345, true, (151493/500000)⟩, ⟨125, true, (179547/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 88, [28, 77, 49], ⟨489, true, (159063/500000)⟩⟩, ⟨.polynomial 0, [10, 52, 92, 91, 64], ⟨234, true, (24747/200000)⟩⟩, ⟨.polynomial 1, [92, 89, 10, 90, 64], ⟨246, true, (93597/500000)⟩⟩, ⟨.polynomial 4, [12, 89, 94, 8, 71], ⟨138, true, (107813/1000000)⟩⟩, ⟨.polynomial 90, [100, 5, 16, 83, 50], ⟨478, true, (13041/125000)⟩⟩, ⟨.polynomial 6, [3, 6, 95, 91, 44], ⟨248, true, (64231/500000)⟩⟩, ⟨.polynomial 99, [50, 31, 101, 81, 37], ⟨589, true, (46591/500000)⟩⟩, ⟨.polynomial 8, [13, 83, 92, 87, 45], ⟨359, true, (127061/1000000)⟩⟩]
def state52 : List Endpoint := [⟨359, true, (127061/1000000)⟩, ⟨589, true, (46591/500000)⟩, ⟨248, true, (64231/500000)⟩, ⟨478, true, (13041/125000)⟩, ⟨138, true, (107813/1000000)⟩, ⟨246, true, (93597/500000)⟩, ⟨234, true, (24747/200000)⟩, ⟨489, true, (159063/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 9, [98, 84, 50, 48, 72], ⟨149, true, (6609/50000)⟩⟩, ⟨.polynomial 10, [63, 0, 51, 10, 75], ⟨189, true, (94787/500000)⟩⟩, ⟨.polynomial 71, [107, 60, 102, 12, 65], ⟨468, true, (203679/1000000)⟩⟩, ⟨.polynomial 95, [24, 90, 107, 31, 27], ⟨347, true, (117559/1000000)⟩⟩, ⟨.polynomial 11, [20, 88, 54, 92, 70], ⟨259, true, (138767/1000000)⟩⟩, ⟨.polynomial 13, [101, 24, 100, 58, 55, 110, 87], ⟨169, true, (76809/500000)⟩⟩, ⟨.polynomial 72, [97, 26, 40, 59, 10, 111, 86], ⟨168, true, (50727/500000)⟩⟩, ⟨.polynomial 73, [90, 26, 8, 111, 40, 27, 85], ⟨789, true, (30337/250000)⟩⟩]
def state53 : List Endpoint := [⟨789, true, (30337/250000)⟩, ⟨168, true, (50727/500000)⟩, ⟨169, true, (76809/500000)⟩, ⟨259, true, (138767/1000000)⟩, ⟨347, true, (117559/1000000)⟩, ⟨468, true, (203679/1000000)⟩, ⟨189, true, (94787/500000)⟩, ⟨149, true, (6609/50000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 96, [101, 109, 64, 114, 100, 110, 30], ⟨56, true, (21813/200000)⟩⟩, ⟨.polynomial 74, [114, 59, 17, 118, 28, 105, 83], ⟨69, true, (29091/250000)⟩⟩, ⟨.polynomial 15, [63, 102, 97, 117, 114, 103, 79], ⟨17, true, (21673/100000)⟩⟩, ⟨.polynomial 97, [23, 15, 8, 104, 22, 102, 58], ⟨568, true, (5373/31250)⟩⟩, ⟨.polynomial 92, [32, 45, 63, 101, 31, 95, 77], ⟨57, true, (79841/500000)⟩⟩, ⟨.polynomial 21, [111, 96, 75, 102, 15, 69, 80], ⟨257, true, (144433/1000000)⟩⟩, ⟨.polynomial 22, [112, 47, 13, 0, 64, 103, 87], ⟨157, true, (135221/1000000)⟩⟩, ⟨.polynomial 25, [24, 110, 77, 23, 17, 9, 89], ⟨689, true, (181131/1000000)⟩⟩]
def state54 : List Endpoint := [⟨689, true, (181131/1000000)⟩, ⟨157, true, (135221/1000000)⟩, ⟨257, true, (144433/1000000)⟩, ⟨57, true, (79841/500000)⟩, ⟨568, true, (5373/31250)⟩, ⟨17, true, (21673/100000)⟩, ⟨69, true, (29091/250000)⟩, ⟨56, true, (21813/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨689, true, (181131/1000000)⟩, ⟨157, true, (135221/1000000)⟩, ⟨257, true, (144433/1000000)⟩, ⟨57, true, (79841/500000)⟩, ⟨568, true, (5373/31250)⟩, ⟨17, true, (21673/100000)⟩, ⟨69, true, (29091/250000)⟩, ⟨56, true, (21813/200000)⟩, ⟨789, true, (30337/250000)⟩, ⟨168, true, (50727/500000)⟩, ⟨169, true, (76809/500000)⟩, ⟨259, true, (138767/1000000)⟩, ⟨347, true, (117559/1000000)⟩, ⟨468, true, (203679/1000000)⟩, ⟨189, true, (94787/500000)⟩, ⟨149, true, (6609/50000)⟩, ⟨359, true, (127061/1000000)⟩, ⟨248, true, (64231/500000)⟩, ⟨478, true, (13041/125000)⟩, ⟨138, true, (107813/1000000)⟩, ⟨246, true, (93597/500000)⟩, ⟨234, true, (24747/200000)⟩, ⟨489, true, (159063/500000)⟩, ⟨469, true, (179833/500000)⟩, ⟨146, true, (352731/1000000)⟩, ⟨456, true, (151821/500000)⟩, ⟨125, true, (179547/500000)⟩, ⟨249, true, (90559/200000)⟩, ⟨123, true, (38151/125000)⟩, ⟨78, true, (178011/500000)⟩, ⟨49, true, (397639/1000000)⟩, ⟨37, true, (374167/1000000)⟩, ⟨237, true, (37703/250000)⟩, ⟨379, true, (9597/62500)⟩, ⟨137, true, (9997/40000)⟩, ⟨127, true, (7693/20000)⟩, ⟨146, false, (142211/250000)⟩, ⟨579, true, (97791/1000000)⟩, ⟨27, false, (536051/1000000)⟩, ⟨134, false, (173111/200000)⟩, ⟨145, true, (26889/200000)⟩, ⟨278, true, (168631/1000000)⟩, ⟨128, true, (289059/1000000)⟩, ⟨16, false, (51813/250000)⟩, ⟨12, false, (249/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 26, 28, 31, 32, 33, 34, 35, 37, 39, 43, 44, 46, 48, 49, 56, 63, 64, 65, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 93, [40, 41, 26, 18, 78, 63, 55], ⟨178, true, (180691/1000000)⟩⟩, ⟨.polynomial 29, [22, 15, 79, 71, 29, 23, 40], ⟨289, true, (213843/1000000)⟩⟩, ⟨.polynomial 30, [90, 87, 22], ⟨24, true, (186597/500000)⟩⟩, ⟨.polynomial 75, [88, 46, 39], ⟨14, false, (85387/125000)⟩⟩, ⟨.polynomial 33, [88, 9, 71], ⟨14, true, (40273/100000)⟩⟩, ⟨.polynomial 76, [90, 85, 18], ⟨48, true, (389679/1000000)⟩⟩, ⟨.polynomial 98, [13, 86, 10], ⟨58, true, (374001/1000000)⟩⟩, ⟨.polynomial 36, [87, 13, 7], ⟨89, true, (78099/200000)⟩⟩]
def state55 : List Endpoint := [⟨89, true, (78099/200000)⟩, ⟨58, true, (374001/1000000)⟩, ⟨48, true, (389679/1000000)⟩, ⟨14, true, (40273/100000)⟩, ⟨14, false, (85387/125000)⟩, ⟨24, true, (186597/500000)⟩, ⟨289, true, (213843/1000000)⟩, ⟨178, true, (180691/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 100, [62, 84, 32], ⟨246, false, (107691/250000)⟩⟩, ⟨.polynomial 41, [85, 84, 19], ⟨129, true, (169809/500000)⟩⟩, ⟨.polynomial 101, [22, 82, 79], ⟨345, true, (303559/1000000)⟩⟩, ⟨.polynomial 94, [23, 45, 78], ⟨134, true, (115121/250000)⟩⟩, ⟨.polynomial 42, [24, 45, 77], ⟨349, true, (364111/1000000)⟩⟩, ⟨.polynomial 44, [80, 31, 12], ⟨148, true, (378019/1000000)⟩⟩, ⟨.polynomial 77, [32, 79, 22], ⟨489, true, (79669/250000)⟩⟩, ⟨.polynomial 79, [44, 53], ⟨278, true, (84733/500000)⟩⟩]
def state56 : List Endpoint := [⟨278, true, (84733/500000)⟩, ⟨489, true, (79669/250000)⟩, ⟨148, true, (378019/1000000)⟩, ⟨349, true, (364111/1000000)⟩, ⟨134, true, (115121/250000)⟩, ⟨345, true, (303559/1000000)⟩, ⟨129, true, (169809/500000)⟩, ⟨246, false, (107691/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 46, [11, 74], ⟨15, true, (131093/1000000)⟩⟩, ⟨.polynomial 80, [42, 53], ⟨145, true, (337/2500)⟩⟩, ⟨.polynomial 81, [0], ⟨134, false, (2163/2500)⟩⟩, ⟨.polynomial 81, [7], ⟨145, false, (134879/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [81, 95, 26, 108, 51, 52, 53], ⟨367, true, (188719/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [82, 96, 27, 109, 15, 38, 6], ⟨468, true, (4083/20000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [83, 97, 28, 110, 25, 24, 59], ⟨567, true, (1843/15625)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [84, 98, 29, 111, 52, 7, 31], ⟨678, true, (42697/250000)⟩⟩]
def state57 : List Endpoint := [⟨678, true, (42697/250000)⟩, ⟨567, true, (1843/15625)⟩, ⟨468, true, (4083/20000)⟩, ⟨367, true, (188719/1000000)⟩, ⟨145, false, (134879/250000)⟩, ⟨134, false, (2163/2500)⟩, ⟨145, true, (337/2500)⟩, ⟨15, true, (131093/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [83, 3, 105, 110, 7, 97, 25], ⟨156, true, (34627/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [21, 92, 30, 109, 87, 69], ⟨27, false, (536021/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,5, false⟩, [22, 93, 31, 110, 84, 9], ⟨57, false, (484273/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [23, 94, 32, 111, 24, 105], ⟨247, true, (36323/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [24, 95, 33, 112, 22, 14], ⟨478, true, (52259/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [86, 38, 109, 111, 119, 57, 108], ⟨236, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [84, 54, 106, 50, 109, 104, 49], ⟨368, true, (96163/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [85, 55, 107, 51, 42, 99, 95], ⟨569, true, (55709/500000)⟩⟩]
def state58 : List Endpoint := [⟨569, true, (55709/500000)⟩, ⟨368, true, (96163/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨478, true, (52259/500000)⟩, ⟨247, true, (36323/250000)⟩, ⟨57, false, (484273/1000000)⟩, ⟨27, false, (536021/1000000)⟩, ⟨156, true, (34627/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [86, 99, 67, 4, 43, 100, 96], ⟨579, true, (1529/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [83, 43, 108, 109, 54, 21, 20], ⟨346, true, (10897/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [84, 44, 109, 110, 88, 49], ⟨146, false, (284387/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [83, 98, 6, 104, 65, 118, 27], ⟨79, true, (212093/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,1, true⟩, [84, 99, 7, 105, 114, 62, 78], ⟨127, true, (192359/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [85, 100, 8, 106, 64, 48, 35], ⟨279, true, (107863/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [86, 101, 9, 107, 26, 111, 57], ⟨137, true, (250831/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [87, 102, 10, 108, 26, 55, 109], ⟨379, true, (154193/1000000)⟩⟩]
def state59 : List Endpoint := [⟨379, true, (154193/1000000)⟩, ⟨137, true, (250831/1000000)⟩, ⟨279, true, (107863/500000)⟩, ⟨127, true, (192359/500000)⟩, ⟨79, true, (212093/1000000)⟩, ⟨146, false, (284387/500000)⟩, ⟨346, true, (10897/50000)⟩, ⟨579, true, (1529/15625)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨379, true, (154193/1000000)⟩, ⟨137, true, (250831/1000000)⟩, ⟨279, true, (107863/500000)⟩, ⟨127, true, (192359/500000)⟩, ⟨79, true, (212093/1000000)⟩, ⟨146, false, (284387/500000)⟩, ⟨346, true, (10897/50000)⟩, ⟨579, true, (1529/15625)⟩, ⟨569, true, (55709/500000)⟩, ⟨368, true, (96163/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨478, true, (52259/500000)⟩, ⟨247, true, (36323/250000)⟩, ⟨57, false, (484273/1000000)⟩, ⟨27, false, (536021/1000000)⟩, ⟨156, true, (34627/200000)⟩, ⟨678, true, (42697/250000)⟩, ⟨567, true, (1843/15625)⟩, ⟨468, true, (4083/20000)⟩, ⟨367, true, (188719/1000000)⟩, ⟨145, false, (134879/250000)⟩, ⟨134, false, (2163/2500)⟩, ⟨145, true, (337/2500)⟩, ⟨278, true, (84733/500000)⟩, ⟨345, true, (303559/1000000)⟩, ⟨129, true, (169809/500000)⟩, ⟨246, false, (107691/250000)⟩, ⟨89, true, (78099/200000)⟩, ⟨58, true, (374001/1000000)⟩, ⟨14, true, (40273/100000)⟩, ⟨14, false, (85387/125000)⟩, ⟨178, true, (180691/1000000)⟩, ⟨689, true, (181131/1000000)⟩, ⟨157, true, (135221/1000000)⟩, ⟨789, true, (30337/250000)⟩, ⟨168, true, (50727/500000)⟩, ⟨347, true, (117559/1000000)⟩, ⟨248, true, (64231/500000)⟩, ⟨234, true, (24747/200000)⟩, ⟨469, true, (179833/500000)⟩, ⟨146, true, (352731/1000000)⟩, ⟨123, true, (38151/125000)⟩, ⟨128, true, (289059/1000000)⟩, ⟨16, false, (51813/250000)⟩, ⟨12, false, (249/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 29, 30, 31, 32, 33, 35, 36, 39, 40, 41, 48, 49, 52, 57, 61, 63, 64, 68, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [48, 62, 11, 68, 40, 15, 35], ⟨167, true, (83543/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [49, 63, 12, 69, 40, 9, 33], ⟨679, true, (87153/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, false⟩, [7, 1, 67, 68, 32, 45], ⟨17, false, (493599/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [8, 2, 68, 69, 41, 44, 13], ⟨237, true, (150951/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, false⟩, [9, 3, 69, 70, 25, 74], ⟨137, false, (567057/1000000)⟩⟩, ⟨.polynomial 83, [90, 89, 11], ⟨34, true, (20197/50000)⟩⟩, ⟨.polynomial 55, [91, 86, 25], ⟨37, true, (374719/1000000)⟩⟩, ⟨.polynomial 57, [91, 86, 25], ⟨48, true, (7803/20000)⟩⟩]
def state60 : List Endpoint := [⟨48, true, (7803/20000)⟩, ⟨37, true, (374719/1000000)⟩, ⟨34, true, (20197/50000)⟩, ⟨137, false, (567057/1000000)⟩, ⟨237, true, (150951/1000000)⟩, ⟨17, false, (493599/1000000)⟩, ⟨679, true, (87153/500000)⟩, ⟨167, true, (83543/500000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 58, [91, 12, 72], ⟨49, true, (398093/1000000)⟩⟩, ⟨.polynomial 59, [89, 88, 25], ⟨78, true, (89197/250000)⟩⟩, ⟨.polynomial 60, [20, 85, 80], ⟨123, true, (305209/1000000)⟩⟩, ⟨.polynomial 61, [23, 13, 75], ⟨249, true, (227009/500000)⟩⟩, ⟨.polynomial 62, [88, 87, 27], ⟨125, true, (71827/200000)⟩⟩, ⟨.polynomial 85, [49, 14, 79], ⟨134, true, (46139/100000)⟩⟩, ⟨.polynomial 66, [82, 79, 31], ⟨456, true, (18997/62500)⟩⟩, ⟨.polynomial 86, [83, 26, 77], ⟨458, true, (145259/500000)⟩⟩]
def state61 : List Endpoint := [⟨458, true, (145259/500000)⟩, ⟨456, true, (18997/62500)⟩, ⟨134, true, (46139/100000)⟩, ⟨125, true, (71827/200000)⟩, ⟨249, true, (227009/500000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨78, true, (89197/250000)⟩, ⟨49, true, (398093/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 67, [82, 81, 15], ⟨146, true, (176543/500000)⟩⟩, ⟨.polynomial 87, [83, 28, 48], ⟨148, true, (378209/1000000)⟩⟩, ⟨.polynomial 68, [83, 82, 16], ⟨469, true, (180153/500000)⟩⟩, ⟨.polynomial 88, [30, 83, 53], ⟨489, true, (159433/500000)⟩⟩, ⟨.polynomial 0, [9, 57, 98, 97, 71], ⟨234, true, (123981/1000000)⟩⟩, ⟨.polynomial 1, [98, 95, 9, 96, 71], ⟨246, true, (187393/1000000)⟩⟩, ⟨.polynomial 4, [11, 95, 100, 8, 78], ⟨138, true, (54011/500000)⟩⟩, ⟨.polynomial 90, [106, 5, 15, 89, 53], ⟨478, true, (3269/31250)⟩⟩]
def state62 : List Endpoint := [⟨478, true, (3269/31250)⟩, ⟨138, true, (54011/500000)⟩, ⟨246, true, (187393/1000000)⟩, ⟨234, true, (123981/1000000)⟩, ⟨489, true, (159433/500000)⟩, ⟨469, true, (180153/500000)⟩, ⟨148, true, (378209/1000000)⟩, ⟨146, true, (176543/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 6, [3, 6, 101, 97, 45], ⟨248, true, (64397/500000)⟩⟩, ⟨.polynomial 99, [53, 32, 107, 87, 38], ⟨589, true, (93433/1000000)⟩⟩, ⟨.polynomial 8, [50, 89, 98, 93, 46], ⟨359, true, (127727/1000000)⟩⟩, ⟨.polynomial 9, [104, 90, 52, 49, 79], ⟨149, true, (66181/500000)⟩⟩, ⟨.polynomial 10, [70, 0, 53, 10, 82], ⟨189, true, (190197/1000000)⟩⟩, ⟨.polynomial 102, [104, 10, 103, 12, 55], ⟨169, true, (77009/500000)⟩⟩, ⟨.polynomial 95, [23, 96, 113, 31, 27], ⟨347, true, (117861/1000000)⟩⟩, ⟨.polynomial 11, [19, 94, 56, 98, 77], ⟨259, true, (139021/1000000)⟩⟩]
def state63 : List Endpoint := [⟨259, true, (139021/1000000)⟩, ⟨347, true, (117861/1000000)⟩, ⟨169, true, (77009/500000)⟩, ⟨189, true, (190197/1000000)⟩, ⟨149, true, (66181/500000)⟩, ⟨359, true, (127727/1000000)⟩, ⟨589, true, (93433/1000000)⟩, ⟨248, true, (64397/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 72, [102, 24, 41, 61, 9, 116, 91], ⟨168, true, (127/1250)⟩⟩, ⟨.polynomial 73, [95, 24, 7, 116, 40, 25, 90], ⟨789, true, (6079/50000)⟩⟩, ⟨.polynomial 96, [106, 114, 67, 119, 105, 115, 29], ⟨56, true, (109167/1000000)⟩⟩, ⟨.polynomial 74, [119, 60, 16, 123, 26, 110, 89], ⟨69, true, (14563/125000)⟩⟩, ⟨.polynomial 15, [65, 107, 102, 122, 119, 108, 85], ⟨17, true, (216731/1000000)⟩⟩, ⟨.polynomial 97, [22, 14, 55, 109, 21, 107, 58], ⟨568, true, (43097/250000)⟩⟩, ⟨.polynomial 92, [30, 45, 65, 106, 29, 100, 83], ⟨57, true, (40011/250000)⟩⟩, ⟨.polynomial 21, [116, 101, 81, 107, 14, 72, 86], ⟨257, true, (4517/31250)⟩⟩]
def state64 : List Endpoint := [⟨257, true, (4517/31250)⟩, ⟨57, true, (40011/250000)⟩, ⟨568, true, (43097/250000)⟩, ⟨17, true, (216731/1000000)⟩, ⟨69, true, (14563/125000)⟩, ⟨56, true, (109167/1000000)⟩, ⟨789, true, (6079/50000)⟩, ⟨168, true, (127/1250)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨257, true, (4517/31250)⟩, ⟨57, true, (40011/250000)⟩, ⟨568, true, (43097/250000)⟩, ⟨17, true, (216731/1000000)⟩, ⟨69, true, (14563/125000)⟩, ⟨56, true, (109167/1000000)⟩, ⟨789, true, (6079/50000)⟩, ⟨168, true, (127/1250)⟩, ⟨259, true, (139021/1000000)⟩, ⟨347, true, (117861/1000000)⟩, ⟨169, true, (77009/500000)⟩, ⟨189, true, (190197/1000000)⟩, ⟨149, true, (66181/500000)⟩, ⟨359, true, (127727/1000000)⟩, ⟨248, true, (64397/500000)⟩, ⟨478, true, (3269/31250)⟩, ⟨138, true, (54011/500000)⟩, ⟨246, true, (187393/1000000)⟩, ⟨234, true, (123981/1000000)⟩, ⟨489, true, (159433/500000)⟩, ⟨469, true, (180153/500000)⟩, ⟨148, true, (378209/1000000)⟩, ⟨146, true, (176543/500000)⟩, ⟨456, true, (18997/62500)⟩, ⟨125, true, (71827/200000)⟩, ⟨249, true, (227009/500000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨78, true, (89197/250000)⟩, ⟨49, true, (398093/1000000)⟩, ⟨48, true, (7803/20000)⟩, ⟨37, true, (374719/1000000)⟩, ⟨34, true, (20197/50000)⟩, ⟨237, true, (150951/1000000)⟩, ⟨379, true, (154193/1000000)⟩, ⟨137, true, (250831/1000000)⟩, ⟨127, true, (192359/500000)⟩, ⟨146, false, (284387/500000)⟩, ⟨579, true, (1529/15625)⟩, ⟨236, true, (119209/1000000)⟩, ⟨27, false, (536021/1000000)⟩, ⟨134, false, (2163/2500)⟩, ⟨145, true, (337/2500)⟩, ⟨278, true, (84733/500000)⟩, ⟨129, true, (169809/500000)⟩, ⟨128, true, (289059/1000000)⟩, ⟨16, false, (51813/250000)⟩, ⟨12, false, (249/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 30, 31, 32, 33, 34, 36, 40, 41, 43, 45, 47, 50, 54, 61, 62, 63, 65, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 22, [78, 37, 12, 0, 43, 69, 54], ⟨157, true, (8459/62500)⟩⟩, ⟨.polynomial 25, [22, 76, 45, 21, 15, 11, 56], ⟨689, true, (90793/500000)⟩⟩, ⟨.polynomial 93, [43, 44, 26, 17, 80, 65, 58], ⟨178, true, (181093/1000000)⟩⟩, ⟨.polynomial 29, [21, 14, 81, 73, 29, 22, 43], ⟨289, true, (3349/15625)⟩⟩, ⟨.polynomial 30, [91, 89, 21], ⟨24, true, (373393/1000000)⟩⟩, ⟨.polynomial 75, [90, 50, 41], ⟨14, false, (341513/500000)⟩⟩, ⟨.polynomial 33, [90, 9, 73], ⟨14, true, (402731/1000000)⟩⟩, ⟨.polynomial 98, [12, 87, 9], ⟨58, true, (74911/200000)⟩⟩]
def state65 : List Endpoint := [⟨58, true, (74911/200000)⟩, ⟨14, true, (402731/1000000)⟩, ⟨14, false, (341513/500000)⟩, ⟨24, true, (373393/1000000)⟩, ⟨289, true, (3349/15625)⟩, ⟨178, true, (181093/1000000)⟩, ⟨689, true, (90793/500000)⟩, ⟨157, true, (8459/62500)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 36, [88, 12, 6], ⟨89, true, (39109/100000)⟩⟩, ⟨.polynomial 100, [64, 85, 31], ⟨246, false, (430409/1000000)⟩⟩, ⟨.polynomial 41, [86, 85, 20], ⟨129, true, (170009/500000)⟩⟩, ⟨.polynomial 94, [20, 45, 78], ⟨134, true, (115423/250000)⟩⟩, ⟨.polynomial 42, [21, 45, 77], ⟨349, true, (182527/500000)⟩⟩, ⟨.polynomial 44, [80, 28, 10], ⟨148, true, (378701/1000000)⟩⟩, ⟨.polynomial 77, [29, 79, 20], ⟨489, true, (79797/250000)⟩⟩, ⟨.polynomial 79, [42, 54], ⟨278, true, (169841/1000000)⟩⟩]
def state66 : List Endpoint := [⟨278, true, (169841/1000000)⟩, ⟨489, true, (79797/250000)⟩, ⟨148, true, (378701/1000000)⟩, ⟨349, true, (182527/500000)⟩, ⟨134, true, (115423/250000)⟩, ⟨129, true, (170009/500000)⟩, ⟨246, false, (430409/1000000)⟩, ⟨89, true, (39109/100000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 46, [9, 74], ⟨15, true, (65547/500000)⟩⟩, ⟨.polynomial 80, [40, 53], ⟨145, true, (67479/500000)⟩⟩, ⟨.polynomial 81, [0], ⟨134, false, (432521/500000)⟩⟩, ⟨.polynomial 81, [7], ⟨145, false, (134577/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [81, 95, 24, 107, 50, 52, 53], ⟨367, true, (47253/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [82, 96, 25, 108, 50, 35, 6], ⟨468, true, (40907/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [83, 97, 26, 109, 23, 22, 59], ⟨567, true, (14761/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [84, 98, 27, 110, 50, 7, 29], ⟨678, true, (10697/62500)⟩⟩]
def state67 : List Endpoint := [⟨678, true, (10697/62500)⟩, ⟨567, true, (14761/125000)⟩, ⟨468, true, (40907/200000)⟩, ⟨367, true, (47253/250000)⟩, ⟨145, false, (134577/250000)⟩, ⟨134, false, (432521/500000)⟩, ⟨145, true, (67479/500000)⟩, ⟨15, true, (65547/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [83, 3, 105, 110, 7, 97, 23], ⟨156, true, (173153/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [19, 92, 28, 109, 87, 71], ⟨27, false, (107201/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,5, false⟩, [20, 93, 29, 110, 84, 9], ⟨57, false, (121063/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [21, 94, 30, 111, 22, 105], ⟨247, true, (72667/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [22, 95, 31, 112, 59, 16], ⟨347, true, (117863/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [23, 96, 32, 113, 58, 15], ⟨478, true, (20937/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [85, 52, 106, 47, 109, 104, 46], ⟨368, true, (96211/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [86, 53, 107, 48, 39, 99, 95], ⟨569, true, (111539/1000000)⟩⟩]
def state68 : List Endpoint := [⟨569, true, (111539/1000000)⟩, ⟨368, true, (96211/1000000)⟩, ⟨478, true, (20937/200000)⟩, ⟨347, true, (117863/1000000)⟩, ⟨247, true, (72667/500000)⟩, ⟨57, false, (121063/250000)⟩, ⟨27, false, (107201/200000)⟩, ⟨156, true, (173153/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [87, 99, 67, 4, 40, 100, 96], ⟨579, true, (97883/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [84, 43, 108, 109, 51, 21, 20], ⟨346, true, (218457/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [85, 44, 109, 110, 89, 46], ⟨146, false, (71093/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [85, 98, 5, 104, 63, 118, 26], ⟨79, true, (212301/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,1, true⟩, [86, 99, 6, 105, 114, 60, 80], ⟨127, true, (24047/62500)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [87, 100, 7, 106, 62, 45, 33], ⟨279, true, (216219/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [88, 101, 8, 107, 26, 111, 54], ⟨137, true, (62827/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [89, 102, 9, 108, 26, 52, 109], ⟨379, true, (7727/50000)⟩⟩]
def state69 : List Endpoint := [⟨379, true, (7727/50000)⟩, ⟨137, true, (62827/250000)⟩, ⟨279, true, (216219/1000000)⟩, ⟨127, true, (24047/62500)⟩, ⟨79, true, (212301/1000000)⟩, ⟨146, false, (71093/125000)⟩, ⟨346, true, (218457/1000000)⟩, ⟨579, true, (97883/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨379, true, (7727/50000)⟩, ⟨137, true, (62827/250000)⟩, ⟨279, true, (216219/1000000)⟩, ⟨127, true, (24047/62500)⟩, ⟨79, true, (212301/1000000)⟩, ⟨146, false, (71093/125000)⟩, ⟨346, true, (218457/1000000)⟩, ⟨579, true, (97883/1000000)⟩, ⟨569, true, (111539/1000000)⟩, ⟨368, true, (96211/1000000)⟩, ⟨478, true, (20937/200000)⟩, ⟨347, true, (117863/1000000)⟩, ⟨247, true, (72667/500000)⟩, ⟨57, false, (121063/250000)⟩, ⟨27, false, (107201/200000)⟩, ⟨156, true, (173153/1000000)⟩, ⟨678, true, (10697/62500)⟩, ⟨567, true, (14761/125000)⟩, ⟨468, true, (40907/200000)⟩, ⟨367, true, (47253/250000)⟩, ⟨145, false, (134577/250000)⟩, ⟨134, false, (432521/500000)⟩, ⟨145, true, (67479/500000)⟩, ⟨15, true, (65547/500000)⟩, ⟨278, true, (169841/1000000)⟩, ⟨129, true, (170009/500000)⟩, ⟨246, false, (430409/1000000)⟩, ⟨89, true, (39109/100000)⟩, ⟨58, true, (74911/200000)⟩, ⟨14, true, (402731/1000000)⟩, ⟨14, false, (341513/500000)⟩, ⟨178, true, (181093/1000000)⟩, ⟨689, true, (90793/500000)⟩, ⟨157, true, (8459/62500)⟩, ⟨17, true, (216731/1000000)⟩, ⟨789, true, (6079/50000)⟩, ⟨168, true, (127/1250)⟩, ⟨248, true, (64397/500000)⟩, ⟨234, true, (123981/1000000)⟩, ⟨469, true, (180153/500000)⟩, ⟨146, true, (176543/500000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨128, true, (289059/1000000)⟩, ⟨16, false, (51813/250000)⟩, ⟨12, false, (249/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 29, 30, 31, 32, 33, 34, 37, 38, 39, 43, 46, 47, 54, 58, 60, 62, 66, 78, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [49, 62, 10, 68, 40, 15, 36], ⟨167, true, (16727/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [50, 63, 11, 69, 40, 9, 33], ⟨679, true, (34919/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, false⟩, [7, 1, 67, 68, 32, 46], ⟨17, false, (246771/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [8, 2, 68, 69, 41, 44, 45], ⟨237, true, (75513/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, false⟩, [9, 3, 69, 70, 25, 74], ⟨137, false, (113387/200000)⟩⟩, ⟨.polynomial 83, [90, 89, 11], ⟨34, true, (404457/1000000)⟩⟩, ⟨.polynomial 55, [91, 86, 25], ⟨37, true, (93753/250000)⟩⟩, ⟨.polynomial 57, [91, 86, 25], ⟨48, true, (78107/200000)⟩⟩]
def state70 : List Endpoint := [⟨48, true, (78107/200000)⟩, ⟨37, true, (93753/250000)⟩, ⟨34, true, (404457/1000000)⟩, ⟨137, false, (113387/200000)⟩, ⟨237, true, (75513/500000)⟩, ⟨17, false, (246771/500000)⟩, ⟨679, true, (34919/200000)⟩, ⟨167, true, (16727/100000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 58, [91, 12, 72], ⟨49, true, (398301/1000000)⟩⟩, ⟨.polynomial 59, [89, 88, 25], ⟨78, true, (11161/31250)⟩⟩, ⟨.polynomial 61, [22, 12, 74], ⟨249, true, (454553/1000000)⟩⟩, ⟨.polynomial 62, [87, 86, 26], ⟨125, true, (359153/1000000)⟩⟩, ⟨.polynomial 64, [23, 83, 80], ⟨345, true, (303863/1000000)⟩⟩, ⟨.polynomial 85, [24, 14, 79], ⟨134, true, (462171/1000000)⟩⟩, ⟨.polynomial 66, [82, 79, 31], ⟨456, true, (38011/125000)⟩⟩, ⟨.polynomial 86, [83, 25, 77], ⟨458, true, (58137/200000)⟩⟩]
def state71 : List Endpoint := [⟨458, true, (58137/200000)⟩, ⟨456, true, (38011/125000)⟩, ⟨134, true, (462171/1000000)⟩, ⟨345, true, (303863/1000000)⟩, ⟨125, true, (359153/1000000)⟩, ⟨249, true, (454553/1000000)⟩, ⟨78, true, (11161/31250)⟩, ⟨49, true, (398301/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 67, [82, 81, 15], ⟨146, true, (35327/100000)⟩⟩, ⟨.polynomial 87, [83, 27, 48], ⟨148, true, (189389/500000)⟩⟩, ⟨.polynomial 68, [83, 82, 16], ⟨469, true, (72119/200000)⟩⟩, ⟨.polynomial 88, [29, 83, 54], ⟨489, true, (63853/200000)⟩⟩, ⟨.polynomial 0, [61, 57, 98, 97, 71], ⟨234, true, (62051/500000)⟩⟩, ⟨.polynomial 1, [98, 95, 10, 96, 71], ⟨246, true, (187481/1000000)⟩⟩, ⟨.polynomial 4, [63, 95, 100, 8, 78], ⟨138, true, (27033/250000)⟩⟩, ⟨.polynomial 90, [106, 5, 15, 89, 53], ⟨478, true, (26187/250000)⟩⟩]
def state72 : List Endpoint := [⟨478, true, (26187/250000)⟩, ⟨138, true, (27033/250000)⟩, ⟨246, true, (187481/1000000)⟩, ⟨234, true, (62051/500000)⟩, ⟨489, true, (63853/200000)⟩, ⟨469, true, (72119/200000)⟩, ⟨148, true, (189389/500000)⟩, ⟨146, true, (35327/100000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 6, [3, 6, 101, 97, 45], ⟨248, true, (16119/125000)⟩⟩, ⟨.polynomial 99, [53, 32, 107, 87, 38], ⟨589, true, (9357/100000)⟩⟩, ⟨.polynomial 8, [13, 89, 98, 93, 46], ⟨359, true, (64033/500000)⟩⟩, ⟨.polynomial 9, [104, 90, 52, 49, 79], ⟨149, true, (132491/1000000)⟩⟩, ⟨.polynomial 10, [71, 0, 53, 10, 82], ⟨189, true, (190633/1000000)⟩⟩, ⟨.polynomial 102, [104, 10, 103, 12, 55], ⟨169, true, (154247/1000000)⟩⟩, ⟨.polynomial 95, [23, 96, 113, 31, 27], ⟨347, true, (118019/1000000)⟩⟩, ⟨.polynomial 11, [20, 94, 56, 98, 78], ⟨259, true, (27837/200000)⟩⟩]
def state73 : List Endpoint := [⟨259, true, (27837/200000)⟩, ⟨347, true, (118019/1000000)⟩, ⟨169, true, (154247/1000000)⟩, ⟨189, true, (190633/1000000)⟩, ⟨149, true, (132491/1000000)⟩, ⟨359, true, (64033/500000)⟩, ⟨589, true, (9357/100000)⟩, ⟨248, true, (16119/125000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 72, [102, 24, 41, 61, 9, 116, 91], ⟨168, true, (50839/500000)⟩⟩, ⟨.polynomial 73, [95, 24, 7, 116, 40, 25, 90], ⟨789, true, (3803/31250)⟩⟩, ⟨.polynomial 96, [106, 114, 67, 119, 105, 115, 29], ⟨56, true, (109211/1000000)⟩⟩, ⟨.polynomial 74, [119, 60, 16, 122, 26, 110, 89], ⟨69, true, (116599/1000000)⟩⟩, ⟨.polynomial 97, [21, 13, 54, 108, 20, 106, 57], ⟨568, true, (10793/62500)⟩⟩, ⟨.polynomial 92, [29, 44, 64, 105, 28, 99, 83], ⟨57, true, (8011/50000)⟩⟩, ⟨.polynomial 21, [115, 100, 81, 106, 13, 71, 86], ⟨257, true, (144593/1000000)⟩⟩, ⟨.polynomial 22, [116, 46, 11, 0, 64, 107, 92], ⟨157, true, (135437/1000000)⟩⟩]
def state74 : List Endpoint := [⟨157, true, (135437/1000000)⟩, ⟨257, true, (144593/1000000)⟩, ⟨57, true, (8011/50000)⟩, ⟨568, true, (10793/62500)⟩, ⟨69, true, (116599/1000000)⟩, ⟨56, true, (109211/1000000)⟩, ⟨789, true, (3803/31250)⟩, ⟨168, true, (50839/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨157, true, (135437/1000000)⟩, ⟨257, true, (144593/1000000)⟩, ⟨57, true, (8011/50000)⟩, ⟨568, true, (10793/62500)⟩, ⟨69, true, (116599/1000000)⟩, ⟨56, true, (109211/1000000)⟩, ⟨789, true, (3803/31250)⟩, ⟨168, true, (50839/500000)⟩, ⟨259, true, (27837/200000)⟩, ⟨347, true, (118019/1000000)⟩, ⟨169, true, (154247/1000000)⟩, ⟨189, true, (190633/1000000)⟩, ⟨149, true, (132491/1000000)⟩, ⟨359, true, (64033/500000)⟩, ⟨248, true, (16119/125000)⟩, ⟨478, true, (26187/250000)⟩, ⟨138, true, (27033/250000)⟩, ⟨246, true, (187481/1000000)⟩, ⟨234, true, (62051/500000)⟩, ⟨489, true, (63853/200000)⟩, ⟨469, true, (72119/200000)⟩, ⟨148, true, (189389/500000)⟩, ⟨146, true, (35327/100000)⟩, ⟨456, true, (38011/125000)⟩, ⟨125, true, (359153/1000000)⟩, ⟨249, true, (454553/1000000)⟩, ⟨78, true, (11161/31250)⟩, ⟨49, true, (398301/1000000)⟩, ⟨48, true, (78107/200000)⟩, ⟨37, true, (93753/250000)⟩, ⟨34, true, (404457/1000000)⟩, ⟨237, true, (75513/500000)⟩, ⟨379, true, (7727/50000)⟩, ⟨137, true, (62827/250000)⟩, ⟨127, true, (24047/62500)⟩, ⟨146, false, (71093/125000)⟩, ⟨579, true, (97883/1000000)⟩, ⟨27, false, (107201/200000)⟩, ⟨134, false, (432521/500000)⟩, ⟨145, true, (67479/500000)⟩, ⟨15, true, (65547/500000)⟩, ⟨278, true, (169841/1000000)⟩, ⟨14, true, (402731/1000000)⟩, ⟨17, true, (216731/1000000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨128, true, (289059/1000000)⟩, ⟨16, false, (51813/250000)⟩, ⟨12, false, (249/1000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 28, 29, 30, 31, 32, 33, 34, 36, 40, 41, 43, 45, 47, 54, 61, 62, 63, 64, 69, 74, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 25, [21, 76, 46, 20, 14, 10, 56], ⟨689, true, (181803/1000000)⟩⟩, ⟨.polynomial 93, [40, 42, 25, 16, 80, 65, 58], ⟨178, true, (181281/1000000)⟩⟩, ⟨.polynomial 29, [20, 13, 81, 73, 46, 21, 40], ⟨289, true, (42921/200000)⟩⟩, ⟨.polynomial 30, [91, 89, 20], ⟨24, true, (373481/1000000)⟩⟩, ⟨.polynomial 75, [90, 51, 39], ⟨14, false, (170749/250000)⟩⟩, ⟨.polynomial 98, [10, 86, 8], ⟨58, true, (374899/1000000)⟩⟩, ⟨.polynomial 36, [87, 10, 5], ⟨89, true, (195701/500000)⟩⟩, ⟨.polynomial 100, [63, 84, 29], ⟨246, false, (17209/40000)⟩⟩]
def state75 : List Endpoint := [⟨246, false, (17209/40000)⟩, ⟨89, true, (195701/500000)⟩, ⟨58, true, (374899/1000000)⟩, ⟨14, false, (170749/250000)⟩, ⟨24, true, (373481/1000000)⟩, ⟨289, true, (42921/200000)⟩, ⟨178, true, (181281/1000000)⟩, ⟨689, true, (181803/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 41, [85, 84, 18], ⟨129, true, (340247/1000000)⟩⟩, ⟨.polynomial 94, [18, 42, 77], ⟨134, true, (462327/1000000)⟩⟩, ⟨.polynomial 42, [19, 42, 76], ⟨349, true, (365559/1000000)⟩⟩, ⟨.polynomial 44, [79, 26, 9], ⟨148, true, (379029/1000000)⟩⟩, ⟨.polynomial 77, [27, 78, 18], ⟨489, true, (79861/250000)⟩⟩, ⟨.polynomial 79, [39, 50], ⟨278, true, (8501/50000)⟩⟩, ⟨.polynomial 80, [37, 49], ⟨145, true, (33757/250000)⟩⟩, ⟨.polynomial 81, [0], ⟨134, false, (216243/250000)⟩⟩]
def state76 : List Endpoint := [⟨134, false, (216243/250000)⟩, ⟨145, true, (33757/250000)⟩, ⟨278, true, (8501/50000)⟩, ⟨489, true, (79861/250000)⟩, ⟨148, true, (379029/1000000)⟩, ⟨349, true, (365559/1000000)⟩, ⟨134, true, (462327/1000000)⟩, ⟨129, true, (340247/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [78, 92, 20, 104, 45, 47, 48], ⟨367, true, (189169/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [79, 93, 21, 105, 45, 31, 4], ⟨468, true, (51187/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [80, 94, 22, 106, 20, 19, 54], ⟨567, true, (118153/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [81, 95, 23, 107, 45, 5, 25], ⟨678, true, (171331/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [80, 3, 102, 107, 60, 94, 20], ⟨156, true, (34633/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [16, 89, 64, 106, 84, 69], ⟨27, false, (267999/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,5, false⟩, [17, 90, 65, 107, 81, 62], ⟨57, false, (484243/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [18, 91, 66, 108, 19, 102], ⟨247, true, (145353/1000000)⟩⟩]
def state77 : List Endpoint := [⟨247, true, (145353/1000000)⟩, ⟨57, false, (484243/1000000)⟩, ⟨27, false, (267999/500000)⟩, ⟨156, true, (34633/200000)⟩, ⟨678, true, (171331/1000000)⟩, ⟨567, true, (118153/1000000)⟩, ⟨468, true, (51187/250000)⟩, ⟨367, true, (189169/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [19, 92, 67, 109, 54, 14], ⟨347, true, (4721/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [20, 93, 68, 110, 53, 13], ⟨478, true, (104787/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [82, 48, 103, 43, 106, 101, 42], ⟨368, true, (24059/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [83, 49, 104, 44, 35, 96, 92], ⟨569, true, (55807/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [84, 96, 62, 4, 36, 97, 93], ⟨579, true, (979/10000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [81, 39, 105, 106, 47, 19, 18], ⟨346, true, (54681/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [82, 40, 106, 107, 86, 42], ⟨146, false, (568723/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [82, 95, 5, 101, 58, 115, 24], ⟨79, true, (53101/250000)⟩⟩]
def state78 : List Endpoint := [⟨79, true, (53101/250000)⟩, ⟨146, false, (568723/1000000)⟩, ⟨346, true, (54681/250000)⟩, ⟨579, true, (979/10000)⟩, ⟨569, true, (55807/500000)⟩, ⟨368, true, (24059/250000)⟩, ⟨478, true, (104787/1000000)⟩, ⟨347, true, (4721/40000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨79, true, (53101/250000)⟩, ⟨146, false, (568723/1000000)⟩, ⟨346, true, (54681/250000)⟩, ⟨579, true, (979/10000)⟩, ⟨569, true, (55807/500000)⟩, ⟨368, true, (24059/250000)⟩, ⟨478, true, (104787/1000000)⟩, ⟨347, true, (4721/40000)⟩, ⟨247, true, (145353/1000000)⟩, ⟨57, false, (484243/1000000)⟩, ⟨27, false, (267999/500000)⟩, ⟨156, true, (34633/200000)⟩, ⟨678, true, (171331/1000000)⟩, ⟨567, true, (118153/1000000)⟩, ⟨468, true, (51187/250000)⟩, ⟨367, true, (189169/1000000)⟩, ⟨134, false, (216243/250000)⟩, ⟨145, true, (33757/250000)⟩, ⟨278, true, (8501/50000)⟩, ⟨349, true, (365559/1000000)⟩, ⟨134, true, (462327/1000000)⟩, ⟨129, true, (340247/1000000)⟩, ⟨246, false, (17209/40000)⟩, ⟨58, true, (374899/1000000)⟩, ⟨14, false, (170749/250000)⟩, ⟨289, true, (42921/200000)⟩, ⟨178, true, (181281/1000000)⟩, ⟨689, true, (181803/1000000)⟩, ⟨157, true, (135437/1000000)⟩, ⟨789, true, (3803/31250)⟩, ⟨168, true, (50839/500000)⟩, ⟨259, true, (27837/200000)⟩, ⟨359, true, (64033/500000)⟩, ⟨248, true, (16119/125000)⟩, ⟨138, true, (27033/250000)⟩, ⟨234, true, (62051/500000)⟩, ⟨469, true, (72119/200000)⟩, ⟨146, true, (35327/100000)⟩, ⟨249, true, (454553/1000000)⟩, ⟨15, true, (65547/500000)⟩, ⟨14, true, (402731/1000000)⟩, ⟨17, true, (216731/1000000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨128, true, (289059/1000000)⟩, ⟨16, false, (51813/250000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 26, 27, 29, 30, 31, 32, 38, 39, 40, 45, 46, 48, 50, 52, 54, 57, 72, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [48, 60, 6, 66, 38, 31, 25], ⟨279, true, (216477/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [49, 61, 7, 67, 21, 71, 35], ⟨137, true, (251569/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [50, 62, 8, 68, 21, 34, 69], ⟨379, true, (77361/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [51, 63, 9, 69, 40, 14, 33], ⟨167, true, (16737/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [52, 64, 10, 70, 40, 8, 31], ⟨679, true, (174741/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, false⟩, [6, 1, 68, 69, 29, 50], ⟨17, false, (246757/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [7, 2, 69, 70, 41, 48, 49], ⟨237, true, (18883/125000)⟩⟩, ⟨.polynomial 83, [90, 89, 9], ⟨34, true, (101181/250000)⟩⟩]
def state79 : List Endpoint := [⟨34, true, (101181/250000)⟩, ⟨237, true, (18883/125000)⟩, ⟨17, false, (246757/500000)⟩, ⟨679, true, (174741/1000000)⟩, ⟨167, true, (16737/100000)⟩, ⟨379, true, (77361/500000)⟩, ⟨137, true, (251569/1000000)⟩, ⟨279, true, (216477/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 55, [91, 86, 23], ⟨37, true, (375169/1000000)⟩⟩, ⟨.polynomial 57, [91, 86, 23], ⟨48, true, (97687/250000)⟩⟩, ⟨.polynomial 58, [91, 10, 72], ⟨49, true, (99601/250000)⟩⟩, ⟨.polynomial 59, [89, 88, 23], ⟨78, true, (357331/1000000)⟩⟩, ⟨.polynomial 61, [20, 11, 74], ⟨249, true, (45483/100000)⟩⟩, ⟨.polynomial 62, [87, 86, 24], ⟨125, true, (71833/200000)⟩⟩, ⟨.polynomial 85, [21, 12, 78], ⟨134, true, (231297/500000)⟩⟩, ⟨.polynomial 66, [81, 78, 28], ⟨456, true, (304153/1000000)⟩⟩]
def state80 : List Endpoint := [⟨456, true, (304153/1000000)⟩, ⟨134, true, (231297/500000)⟩, ⟨125, true, (71833/200000)⟩, ⟨249, true, (45483/100000)⟩, ⟨78, true, (357331/1000000)⟩, ⟨49, true, (99601/250000)⟩, ⟨48, true, (97687/250000)⟩, ⟨37, true, (375169/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 67, [80, 79, 12], ⟨146, true, (35337/100000)⟩⟩, ⟨.polynomial 87, [81, 23, 43], ⟨148, true, (94767/250000)⟩⟩, ⟨.polynomial 68, [81, 80, 13], ⟨469, true, (360741/1000000)⟩⟩, ⟨.polynomial 88, [25, 81, 48], ⟨489, true, (319483/1000000)⟩⟩, ⟨.polynomial 0, [62, 53, 96, 95, 70], ⟨234, true, (388/3125)⟩⟩, ⟨.polynomial 1, [96, 93, 8, 94, 70], ⟨246, true, (93763/500000)⟩⟩, ⟨.polynomial 4, [64, 93, 98, 7, 77], ⟨138, true, (3381/31250)⟩⟩, ⟨.polynomial 90, [104, 5, 13, 87, 47], ⟨478, true, (104821/1000000)⟩⟩]
def state81 : List Endpoint := [⟨478, true, (104821/1000000)⟩, ⟨138, true, (3381/31250)⟩, ⟨246, true, (93763/500000)⟩, ⟨234, true, (388/3125)⟩, ⟨489, true, (319483/1000000)⟩, ⟨469, true, (360741/1000000)⟩, ⟨148, true, (94767/250000)⟩, ⟨146, true, (35337/100000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨478, true, (104821/1000000)⟩, ⟨138, true, (3381/31250)⟩, ⟨246, true, (93763/500000)⟩, ⟨234, true, (388/3125)⟩, ⟨489, true, (319483/1000000)⟩, ⟨469, true, (360741/1000000)⟩, ⟨148, true, (94767/250000)⟩, ⟨146, true, (35337/100000)⟩, ⟨456, true, (304153/1000000)⟩, ⟨125, true, (71833/200000)⟩, ⟨249, true, (45483/100000)⟩, ⟨78, true, (357331/1000000)⟩, ⟨49, true, (99601/250000)⟩, ⟨48, true, (97687/250000)⟩, ⟨37, true, (375169/1000000)⟩, ⟨34, true, (101181/250000)⟩, ⟨237, true, (18883/125000)⟩, ⟨17, false, (246757/500000)⟩, ⟨379, true, (77361/500000)⟩, ⟨137, true, (251569/1000000)⟩, ⟨146, false, (568723/1000000)⟩, ⟨579, true, (979/10000)⟩, ⟨368, true, (24059/250000)⟩, ⟨57, false, (484243/1000000)⟩, ⟨27, false, (267999/500000)⟩, ⟨134, false, (216243/250000)⟩, ⟨145, true, (33757/250000)⟩, ⟨278, true, (8501/50000)⟩, ⟨129, true, (340247/1000000)⟩, ⟨246, false, (17209/40000)⟩, ⟨58, true, (374899/1000000)⟩, ⟨157, true, (135437/1000000)⟩, ⟨15, true, (65547/500000)⟩, ⟨14, true, (402731/1000000)⟩, ⟨17, true, (216731/1000000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨128, true, (289059/1000000)⟩, ⟨16, false, (51813/250000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (6101507877911/11000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 25, 27, 29, 33, 34, 40, 41, 42, 45, 46, 47, 52, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 6, [3, 6, 66, 62, 25], ⟨248, true, (129029/1000000)⟩⟩, ⟨.polynomial 99, [31, 22, 72, 52, 24], ⟨589, true, (46827/500000)⟩⟩, ⟨.polynomial 9, [68, 54, 30, 28, 45], ⟨149, true, (132557/1000000)⟩⟩, ⟨.polynomial 10, [39, 0, 31, 9, 48], ⟨189, true, (95433/500000)⟩⟩, ⟨.polynomial 102, [68, 9, 67, 11, 33], ⟨169, true, (77183/500000)⟩⟩, ⟨.polynomial 95, [19, 60, 77, 24, 22], ⟨347, true, (23621/200000)⟩⟩, ⟨.polynomial 11, [16, 58, 34, 62, 44], ⟨259, true, (69637/500000)⟩⟩, ⟨.polynomial 72, [66, 20, 29, 40, 8, 80, 56], ⟨168, true, (2543/25000)⟩⟩]
def state82 : List Endpoint := [⟨168, true, (2543/25000)⟩, ⟨259, true, (69637/500000)⟩, ⟨347, true, (23621/200000)⟩, ⟨169, true, (77183/500000)⟩, ⟨189, true, (95433/500000)⟩, ⟨149, true, (132557/1000000)⟩, ⟨589, true, (46827/500000)⟩, ⟨248, true, (129029/1000000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 73, [59, 20, 6, 80, 29, 21, 55], ⟨789, true, (121761/1000000)⟩⟩, ⟨.polynomial 74, [82, 37, 14, 85, 21, 73, 54], ⟨69, true, (2333/20000)⟩⟩, ⟨.polynomial 21, [76, 61, 46, 67, 9, 41, 49], ⟨257, true, (144623/1000000)⟩⟩, ⟨.polynomial 22, [77, 32, 8, 0, 39, 68, 55], ⟨157, true, (13549/100000)⟩⟩, ⟨.polynomial 25, [18, 75, 48, 17, 11, 7, 57], ⟨689, true, (181913/1000000)⟩⟩, ⟨.polynomial 93, [39, 40, 22, 13, 79, 64, 59], ⟨178, true, (181373/1000000)⟩⟩, ⟨.polynomial 29, [17, 10, 80, 72, 49, 18, 39], ⟨289, true, (42949/200000)⟩⟩, ⟨.polynomial 30, [90, 88, 17], ⟨24, true, (186763/500000)⟩⟩]
def state83 : List Endpoint := [⟨24, true, (186763/500000)⟩, ⟨289, true, (42949/200000)⟩, ⟨178, true, (181373/1000000)⟩, ⟨689, true, (181913/1000000)⟩, ⟨157, true, (13549/100000)⟩, ⟨257, true, (144623/1000000)⟩, ⟨69, true, (2333/20000)⟩, ⟨789, true, (121761/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 75, [89, 53, 36], ⟨14, false, (27319/40000)⟩⟩, ⟨.polynomial 36, [85, 7, 4], ⟨89, true, (391563/1000000)⟩⟩, ⟨.polynomial 100, [63, 82, 25], ⟨246, false, (3441/8000)⟩⟩, ⟨.polynomial 41, [83, 82, 14], ⟨129, true, (170183/500000)⟩⟩, ⟨.polynomial 94, [14, 39, 75], ⟨134, true, (231337/500000)⟩⟩, ⟨.polynomial 42, [15, 39, 74], ⟨349, true, (365827/1000000)⟩⟩, ⟨.polynomial 44, [77, 22, 8], ⟨148, true, (189597/500000)⟩⟩, ⟨.polynomial 77, [23, 76, 14], ⟨489, true, (159791/500000)⟩⟩]
def state84 : List Endpoint := [⟨489, true, (159791/500000)⟩, ⟨148, true, (189597/500000)⟩, ⟨349, true, (365827/1000000)⟩, ⟨134, true, (231337/500000)⟩, ⟨129, true, (170183/500000)⟩, ⟨246, false, (3441/8000)⟩, ⟨89, true, (391563/1000000)⟩, ⟨14, false, (27319/40000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 79, [35, 48], ⟨278, true, (42527/250000)⟩⟩, ⟨.polynomial 80, [33, 45], ⟨145, true, (135063/1000000)⟩⟩, ⟨.polynomial 81, [0], ⟨134, false, (864937/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [77, 90, 17, 102, 41, 43, 45], ⟨367, true, (189251/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [78, 91, 18, 103, 41, 27, 4], ⟨468, true, (102429/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [79, 92, 19, 104, 40, 4, 20], ⟨678, true, (5357/31250)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [78, 2, 99, 104, 62, 91, 18], ⟨156, true, (173173/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [14, 86, 65, 103, 15, 97], ⟨247, true, (145363/1000000)⟩⟩]
def state85 : List Endpoint := [⟨247, true, (145363/1000000)⟩, ⟨156, true, (173173/1000000)⟩, ⟨678, true, (5357/31250)⟩, ⟨468, true, (102429/500000)⟩, ⟨367, true, (189251/1000000)⟩, ⟨134, false, (864937/1000000)⟩, ⟨145, true, (135063/1000000)⟩, ⟨278, true, (42527/250000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨247, true, (145363/1000000)⟩, ⟨156, true, (173173/1000000)⟩, ⟨678, true, (5357/31250)⟩, ⟨468, true, (102429/500000)⟩, ⟨134, false, (864937/1000000)⟩, ⟨145, true, (135063/1000000)⟩, ⟨278, true, (42527/250000)⟩, ⟨148, true, (189597/500000)⟩, ⟨349, true, (365827/1000000)⟩, ⟨134, true, (231337/500000)⟩, ⟨129, true, (170183/500000)⟩, ⟨246, false, (3441/8000)⟩, ⟨89, true, (391563/1000000)⟩, ⟨14, false, (27319/40000)⟩, ⟨289, true, (42949/200000)⟩, ⟨178, true, (181373/1000000)⟩, ⟨689, true, (181913/1000000)⟩, ⟨168, true, (2543/25000)⟩, ⟨259, true, (69637/500000)⟩, ⟨169, true, (77183/500000)⟩, ⟨149, true, (132557/1000000)⟩, ⟨248, true, (129029/1000000)⟩, ⟨138, true, (3381/31250)⟩, ⟨246, true, (93763/500000)⟩, ⟨234, true, (388/3125)⟩, ⟨469, true, (360741/1000000)⟩, ⟨146, true, (35337/100000)⟩, ⟨249, true, (45483/100000)⟩, ⟨49, true, (99601/250000)⟩, ⟨48, true, (97687/250000)⟩, ⟨34, true, (101181/250000)⟩, ⟨14, true, (402731/1000000)⟩, ⟨17, true, (216731/1000000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨128, true, (289059/1000000)⟩, ⟨16, false, (51813/250000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 24, 25, 27, 29, 31, 33, 34, 35, 37, 39, 42, 44, 45, 47, 65, 66, 67, 68, 69, 70, 72, 73, 74, 77, 78, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [13, 46, 32, 62, 30, 9], ⟨347, true, (3691/31250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [14, 47, 33, 63, 30, 8], ⟨478, true, (52421/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [42, 28, 56, 25, 20, 49, 45], ⟨569, true, (22331/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [41, 22, 56, 57, 27, 12, 11], ⟨346, true, (13679/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [42, 23, 57, 58, 44, 24], ⟨146, false, (71089/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [42, 47, 3, 53, 33, 66, 17], ⟨79, true, (26557/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [43, 48, 4, 54, 33, 24, 20], ⟨279, true, (216613/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [44, 49, 5, 55, 16, 58, 29], ⟨137, true, (251711/1000000)⟩⟩]
def state86 : List Endpoint := [⟨137, true, (251711/1000000)⟩, ⟨279, true, (216613/1000000)⟩, ⟨79, true, (26557/125000)⟩, ⟨146, false, (71089/125000)⟩, ⟨346, true, (13679/62500)⟩, ⟨569, true, (22331/200000)⟩, ⟨478, true, (52421/500000)⟩, ⟨347, true, (3691/31250)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [45, 50, 6, 56, 34, 9, 25], ⟨167, true, (2616/15625)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [46, 51, 7, 57, 34, 6, 25], ⟨679, true, (5463/31250)⟩⟩, ⟨.polynomial 83, [74, 73, 6], ⟨34, true, (6326/15625)⟩⟩, ⟨.polynomial 57, [74, 69, 14], ⟨48, true, (195429/500000)⟩⟩, ⟨.polynomial 58, [74, 6, 56], ⟨49, true, (49807/125000)⟩⟩, ⟨.polynomial 59, [72, 71, 15], ⟨78, true, (22339/62500)⟩⟩, ⟨.polynomial 61, [14, 7, 58], ⟨249, true, (7109/15625)⟩⟩, ⟨.polynomial 62, [70, 69, 16], ⟨125, true, (359173/1000000)⟩⟩]
def state87 : List Endpoint := [⟨125, true, (359173/1000000)⟩, ⟨249, true, (7109/15625)⟩, ⟨78, true, (22339/62500)⟩, ⟨49, true, (49807/125000)⟩, ⟨48, true, (195429/500000)⟩, ⟨34, true, (6326/15625)⟩, ⟨679, true, (5463/31250)⟩, ⟨167, true, (2616/15625)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨125, true, (359173/1000000)⟩, ⟨249, true, (7109/15625)⟩, ⟨78, true, (22339/62500)⟩, ⟨49, true, (49807/125000)⟩, ⟨48, true, (195429/500000)⟩, ⟨34, true, (6326/15625)⟩, ⟨679, true, (5463/31250)⟩, ⟨167, true, (2616/15625)⟩, ⟨137, true, (251711/1000000)⟩, ⟨146, false, (71089/125000)⟩, ⟨478, true, (52421/500000)⟩, ⟨347, true, (3691/31250)⟩, ⟨134, false, (864937/1000000)⟩, ⟨145, true, (135063/1000000)⟩, ⟨278, true, (42527/250000)⟩, ⟨129, true, (170183/500000)⟩, ⟨246, false, (3441/8000)⟩, ⟨14, false, (27319/40000)⟩, ⟨178, true, (181373/1000000)⟩, ⟨248, true, (129029/1000000)⟩, ⟨14, true, (402731/1000000)⟩, ⟨17, true, (216731/1000000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨128, true, (289059/1000000)⟩, ⟨16, false, (51813/250000)⟩, ⟨149, false, (321200918117/605000000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨129, false, (143004649/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 14, 15, 20, 21, 22, 26, 27, 29, 31, 37, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 72, 73, 76, 78, 79, 81, 82, 83] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.polynomial 85, [11, 8, 35], ⟨134, true, (462823/1000000)⟩⟩, ⟨.polynomial 67, [36, 35, 8], ⟨146, true, (22089/62500)⟩⟩, ⟨.polynomial 87, [37, 12, 20], ⟨148, true, (75843/200000)⟩⟩, ⟨.polynomial 68, [37, 36, 9], ⟨469, true, (22551/62500)⟩⟩, ⟨.polynomial 0, [26, 23, 48, 47, 32], ⟨234, true, (31047/250000)⟩⟩, ⟨.polynomial 1, [48, 46, 6, 47, 32], ⟨246, true, (3751/20000)⟩⟩, ⟨.polynomial 89, [11, 41, 52, 5, 23], ⟨347, true, (14769/125000)⟩⟩, ⟨.polynomial 90, [53, 4, 11, 42, 24], ⟨478, true, (5243/50000)⟩⟩]
def state88 : List Endpoint := [⟨478, true, (5243/50000)⟩, ⟨347, true, (14769/125000)⟩, ⟨246, true, (3751/20000)⟩, ⟨234, true, (31047/250000)⟩, ⟨469, true, (22551/62500)⟩, ⟨148, true, (75843/200000)⟩, ⟨146, true, (22089/62500)⟩, ⟨134, true, (462823/1000000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 6, [3, 5, 51, 48, 20], ⟨248, true, (32267/250000)⟩⟩, ⟨.polynomial 102, [51, 5, 50, 7, 25], ⟨169, true, (15443/100000)⟩⟩, ⟨.polynomial 11, [11, 42, 25, 46, 35], ⟨259, true, (3483/25000)⟩⟩, ⟨.polynomial 74, [58, 26, 7, 60, 14, 53, 40], ⟨69, true, (29169/250000)⟩⟩, ⟨.polynomial 25, [9, 53, 35, 8, 3, 2, 41], ⟨689, true, (18197/100000)⟩⟩, ⟨.polynomial 93, [26, 27, 13, 5, 56, 44, 43], ⟨178, true, (9071/50000)⟩⟩, ⟨.polynomial 30, [62, 61, 8], ⟨24, true, (7471/20000)⟩⟩, ⟨.polynomial 103, [63, 3, 56], ⟨29, true, (75669/250000)⟩⟩]
def state89 : List Endpoint := [⟨29, true, (75669/250000)⟩, ⟨24, true, (7471/20000)⟩, ⟨178, true, (9071/50000)⟩, ⟨689, true, (18197/100000)⟩, ⟨69, true, (29169/250000)⟩, ⟨259, true, (3483/25000)⟩, ⟨169, true, (15443/100000)⟩, ⟨248, true, (32267/250000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨29, true, (75669/250000)⟩, ⟨24, true, (7471/20000)⟩, ⟨178, true, (9071/50000)⟩, ⟨689, true, (18197/100000)⟩, ⟨259, true, (3483/25000)⟩, ⟨169, true, (15443/100000)⟩, ⟨478, true, (5243/50000)⟩, ⟨347, true, (14769/125000)⟩, ⟨246, true, (3751/20000)⟩, ⟨469, true, (22551/62500)⟩, ⟨146, true, (22089/62500)⟩, ⟨78, true, (22339/62500)⟩, ⟨48, true, (195429/500000)⟩, ⟨146, false, (71089/125000)⟩, ⟨14, true, (402731/1000000)⟩, ⟨17, true, (216731/1000000)⟩, ⟨16, false, (51813/250000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨124, false, (220/251)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 5, 6, 8, 9, 10, 12, 14, 18, 20, 25, 36, 37, 40, 42, 45, 47, 48, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 66] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 75, [33, 16, 13], ⟨14, false, (170741/250000)⟩⟩, ⟨.polynomial 41, [29, 28, 6], ⟨129, true, (34043/100000)⟩⟩, ⟨.polynomial 101, [9, 27, 25], ⟨345, true, (38019/125000)⟩⟩, ⟨.polynomial 104, [26, 9, 22], ⟨458, true, (14543/50000)⟩⟩, ⟨.polynomial 44, [25, 10, 6], ⟨148, true, (4741/12500)⟩⟩, ⟨.polynomial 105, [2], ⟨135, false, (86981/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [5, 27, 21, 38, 18, 1], ⟨478, true, (10487/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [25, 17, 35, 15, 11, 29, 27], ⟨569, true, (111677/1000000)⟩⟩]
def state90 : List Endpoint := [⟨569, true, (111677/1000000)⟩, ⟨478, true, (10487/100000)⟩, ⟨135, false, (86981/125000)⟩, ⟨148, true, (4741/12500)⟩, ⟨458, true, (14543/50000)⟩, ⟨345, true, (38019/125000)⟩, ⟨129, true, (34043/100000)⟩, ⟨14, false, (170741/250000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [25, 27, 1, 31, 17, 0, 11], ⟨679, true, (21857/125000)⟩⟩]
def state91 : List Endpoint := [⟨679, true, (21857/125000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-195429/500000),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-402731/1000000),[])]
def factor2 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-34043/100000),[])]
def factor3 : Polynomial := [((86981/125000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor4 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((86981/125000),[])]
def factor5 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((35457/50000),[]), (1,[3, 10])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-21857/125000),[])]
def factor10 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-22339/62500),[])]
def factor15 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-22089/62500),[])]
def factor16 : Polynomial := [(1,[5]),(-1,[3])]
def factor17 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[6]), (-1,[1])]
def factor20 : Polynomial := [(1,[4]),(-1,[3])]
def factor21 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation22
def factor22 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor23 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-7471/20000),[])]
def factor25 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-75669/250000),[])]
def factor26 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347/500),[])]
def factor28 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state91, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (195429/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((195429/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (402731/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((402731/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (34043/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((34043/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (38019/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((38019/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (86981/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((86981/125000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (14543/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((14543/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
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
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (21857/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((21857/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨578, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (22339/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((22339/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (22089/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((22089/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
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
  · have he := p.projected_budgets.2.t1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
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
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨24, true, (7471/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((7471/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (75669/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((75669/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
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
  · have he := hb (⟨124, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((32581/200000),(203537/500000)), ((8799/50000),(8431/20000)), ((575121/1000000),(164741/200000)), ((525783/1000000),(165649/250000)), ((495767/1000000),(143803/250000)), ((350353/500000),(161961/200000)), ((135509/1000000),(8431/20000)), ((43301/200000),(242247/500000)), ((60171/100000),(220/251)), ((480929/1000000),(387629/500000)), ((200523/250000),(926303/1000000)), ((67537/500000),(218189/1000000)), ((305781/1000000),(464863/1000000)), ((99159/125000),1)]

def box0 : Box := [((31/251),(118441/250000)), ((31/251),(528279/1000000)), ((529671/1000000),(220/251)), ((495767/1000000),(220/251)), ((23343/55000),(165649/250000)), ((529671/1000000),(220/251)), ((62473/500000),(110777/200000)), ((43301/200000),(580439/1000000)), ((17231/50000),(220/251)), ((419561/1000000),(156699/200000)), ((702049/1000000),1), ((31/251),(87019/200000)), ((86813/500000),(31657/55000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(495767/1000000)⟩, ⟨0,11,false,(485637/1000000)⟩, ⟨1,0,false,(118441/250000)⟩, ⟨2,12,true,(86813/500000)⟩, ⟨3,4,false,(864863/1000000)⟩, ⟨4,4,false,(52713/62500)⟩, ⟨5,4,false,(165649/250000)⟩, ⟨5,11,false,(87019/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(118441/250000)), ((31/251),(528279/1000000)), ((529671/1000000),(220/251)), ((495767/1000000),(220/251)), ((23343/55000),(165649/250000)), ((529671/1000000),(161961/200000)), ((135509/1000000),(527317/1000000)), ((43301/200000),(289251/500000)), ((184281/500000),(220/251)), ((419561/1000000),(387629/500000)), ((702049/1000000),1), ((31/251),(87019/200000)), ((86813/500000),(464863/1000000)), ((99159/125000),1)]
def cutGroup1 : List Cut := [⟨6,5,false,(161961/200000)⟩, ⟨6,12,false,(464863/1000000)⟩, ⟨6,13,true,(99159/125000)⟩, ⟨7,6,true,(135509/1000000)⟩, ⟨8,6,false,(527317/1000000)⟩, ⟨8,7,false,(289251/500000)⟩, ⟨9,8,true,(184281/500000)⟩, ⟨10,9,false,(387629/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(118441/250000)), ((135509/1000000),(528279/1000000)), ((529671/1000000),(864491/1000000)), ((495767/1000000),(161961/200000)), ((23343/55000),(165649/250000)), ((529671/1000000),(161961/200000)), ((135509/1000000),(8431/20000)), ((43301/200000),(242247/500000)), ((60171/100000),(220/251)), ((480929/1000000),(387629/500000)), ((702049/1000000),1), ((31/251),(87019/200000)), ((86813/500000),(464863/1000000)), ((99159/125000),1)]
def cutGroup2 : List Cut := [⟨11,6,false,(8431/20000)⟩, ⟨12,8,true,(33817/62500)⟩, ⟨13,8,true,(60171/100000)⟩, ⟨14,9,true,(480929/1000000)⟩, ⟨15,7,false,(242247/500000)⟩, ⟨16,3,false,(161961/200000)⟩, ⟨17,2,false,(864491/1000000)⟩, ⟨18,1,true,(135509/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((32581/200000),(109643/250000)), ((135509/1000000),(8431/20000)), ((575121/1000000),(864491/1000000)), ((495767/1000000),(165649/250000)), ((495767/1000000),(165649/250000)), ((26937/50000),(161961/200000)), ((135509/1000000),(8431/20000)), ((43301/200000),(242247/500000)), ((60171/100000),(220/251)), ((480929/1000000),(387629/500000)), ((702049/1000000),1), ((31/251),(87019/200000)), ((86813/500000),(464863/1000000)), ((99159/125000),1)]
def cutGroup3 : List Cut := [⟨19,1,false,(8431/20000)⟩, ⟨20,3,false,(165649/250000)⟩, ⟨20,4,true,(495767/1000000)⟩, ⟨21,0,false,(109643/250000)⟩, ⟨22,2,true,(575121/1000000)⟩, ⟨22,5,true,(26937/50000)⟩, ⟨23,0,true,(5103/40000)⟩, ⟨24,0,true,(32581/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((32581/200000),(203537/500000)), ((8799/50000),(8431/20000)), ((575121/1000000),(864491/1000000)), ((514363/1000000),(165649/250000)), ((495767/1000000),(165649/250000)), ((350353/500000),(161961/200000)), ((135509/1000000),(8431/20000)), ((43301/200000),(242247/500000)), ((60171/100000),(220/251)), ((480929/1000000),(387629/500000)), ((702049/1000000),1), ((67537/500000),(135869/500000)), ((305781/1000000),(464863/1000000)), ((99159/125000),1)]
def cutGroup4 : List Cut := [⟨25,1,true,(8799/50000)⟩, ⟨0,3,true,(514363/1000000)⟩, ⟨0,11,false,(135869/500000)⟩, ⟨1,0,false,(203537/500000)⟩, ⟨1,5,true,(141409/250000)⟩, ⟨26,11,true,(67537/500000)⟩, ⟨27,5,true,(350353/500000)⟩, ⟨2,12,true,(305781/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def cutGroup5 : List Cut := [⟨28,2,false,(164741/200000)⟩, ⟨28,10,true,(200523/250000)⟩, ⟨5,3,true,(525783/1000000)⟩, ⟨5,4,false,(143803/250000)⟩, ⟨5,10,false,(926303/1000000)⟩, ⟨5,11,false,(218189/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state91, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  exact hbox

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state91, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor6.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor6 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hFQR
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
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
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
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hkept88 := retain_endpoints hstate87 retainChecked88
  have hstate88 := replayWithCorners_sound hs hx hr hkept88 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  exact coordinate_false p hbox hs hstate91


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRppmmm.bounds_hold p hc  hEHQ hACP hAEP hAPR hBHP
  exact Stage0.excluded p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rppmmmmmm
