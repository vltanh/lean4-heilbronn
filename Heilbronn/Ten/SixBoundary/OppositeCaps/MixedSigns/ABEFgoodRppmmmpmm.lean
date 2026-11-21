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

/-! The scalar contradiction of the AB/EF route Rppmmmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rppmmmpmm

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

def facts : List SFact := [Bracket.fact (2,5,6) true, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,8) true, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (1,7,8) false, Bracket.fact (6,8,1) true, Bracket.fact (7,2,8) true, Bracket.fact (7,2,5) false, Bracket.fact (7,0,9) false, Bracket.fact (1,6,4) true, Bracket.fact (7,0,8) true, Bracket.fact (6,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) false hFQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb13 := (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (1,6,4) true) :: (Bracket.fact (7,0,8) true) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb5
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 5, .central true, .hull 2, false, true⟩, ⟨4, .central false, .hull 3, .hull 4, false, true⟩, ⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .hull 6, .central true, .hull 2, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩]) ht5 (by rfl)
  let tb20 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,8) true) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (1,7,8) false) :: tb13
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 4, .central true, .hull 2, false, false⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .hull 3, .central true, .hull 2, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht13 (by rfl)
  have hf20 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (0,4,7) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 5) (V 1) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,6)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (4,5,6)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (2,5,6) true
    change 0 < sarea (W 2) (W 5) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb22 := (Bracket.fact (2,5,6) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨489, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨289, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,8,9) false (43898356731/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((43898356731/63001000000))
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
    cap_seed hs (3,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52059629949/63001000000))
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
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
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
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(-1,[245, 269]), (1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (-1,[45, 357]), (1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,2,3,4,8⟩
def clause : Clause := [[(-1,[235, 458]), (-1,[245, 358]), (1,[258, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,2,3,4,9⟩
def clause : Clause := [[(-1,[235, 459]), (1,[245, 359]), (-1,[259, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,2,4,8,9⟩
def clause : Clause := [[(1,[245, 589]), (-1,[258, 459]), (-1,[259, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 5 7 8 9
def clause : Clause := [[(-1,[578, 249]), (1,[789, 245]), (-1,[589, 247]), (-1,[579, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 1 6 8 9
def clause : Clause := [[(-1,[168, 249]), (1,[689, 124]), (-1,[189, 246]), (-1,[169, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 9 4 5 1 6
def clause : Clause := [[(-1,[145, 269]), (1,[156, 249]), (-1,[146, 259]), (-1,[456, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (1,[17, 345]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (-1,[479, 35]), (1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(-1,[146, 357]), (1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 6 2 4 1 8
def clause : Clause := [[(-1,[124, 368]), (-1,[148, 236]), (1,[128, 346]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (-1,[134, 256]), (1,[124, 356]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 5 6 2 4 1 8
def clause : Clause := [[(1,[124, 568]), (-1,[148, 256]), (-1,[128, 456]), (-1,[248, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (1,[489, 257]), (-1,[289, 457]), (-1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 5 8 4 6 7 9
def clause : Clause := [[(-1,[467, 589]), (1,[679, 458]), (-1,[479, 568]), (-1,[469, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 8 2 3 4 9
def clause : Clause := [[(-1,[234, 789]), (1,[349, 278]), (-1,[249, 378]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 8 2 4 5 9
def clause : Clause := [[(1,[245, 789]), (-1,[459, 278]), (-1,[259, 478]), (-1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 8 3 4 5 1
def clause : Clause := [[(1,[345, 178]), (-1,[145, 378]), (-1,[135, 478]), (-1,[134, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := earSupportTerms (0,6,4,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := earSupportTerms (1,2,3,8,4) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := earSupportTerms (9,2,3,8,4) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(1,[246, 279]), (-1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 0 4 3 1 6 8
def clause : Clause := [[(-1,[136, 48]), (1,[168, 34]), (-1,[368, 14]), (-1,[138, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 2 9 0 4 5 6
def clause : Clause := [[(-1,[45, 269]), (-1,[456, 29]), (1,[56, 249]), (-1,[46, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [[(1,[245, 379]), (-1,[459, 237]), (-1,[259, 347]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 5 7 0 4 8 9
def clause : Clause := [[(-1,[48, 579]), (1,[489, 57]), (-1,[89, 457]), (-1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 5 9 0 2 4 1
def clause : Clause := [[(-1,[24, 159]), (1,[124, 59]), (-1,[14, 259]), (1,[12, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 1 6 2 4 5 9
def clause : Clause := [[(-1,[245, 169]), (-1,[459, 126]), (-1,[259, 146]), (1,[249, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (2,4,5,9)
def clause : Clause := [[(-1,[245]), (-1,[259]), (1,[249]), (1,[459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.supportPent (7,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 0 1 2 4 5 9
def clause : Clause := [[(-1,[245, 19]), (1,[459, 12]), (-1,[259, 14]), (1,[249, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (0,2,4,1)
def clause : Clause := [[(-1,[24]), (-1,[14]), (1,[12]), (1,[124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C95

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C51.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C52.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C53.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 0 6 4 9 1 true (38/125) (66/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,6,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,6,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (6,4,9) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (6,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 1 2 3 8 4 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,2,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,3,8) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 9 2 3 8 4 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,2,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,3,8) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    signed_clause hs C95.terms (by
      have h := p.upper_area.2
      norm_num [C95.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [89, 59, 88, 64, 11], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 1, [72, 66, 70, 67, 8], ⟨234, true, (54067/500000)⟩⟩, ⟨.polynomial 2, [69, 58, 66, 65, 10], ⟨246, true, (120173/1000000)⟩⟩, ⟨.polynomial 3, [89, 50, 87, 53, 23], ⟨356, true, (25599/200000)⟩⟩, ⟨.polynomial 4, [2, 54, 75, 58, 8], ⟨235, true, (71387/500000)⟩⟩, ⟨.polynomial 5, [76, 56, 74, 58, 19], ⟨138, true, (100951/1000000)⟩⟩, ⟨.polynomial 6, [95, 43, 86, 72, 23], ⟨247, true, (120173/1000000)⟩⟩, ⟨.polynomial 7, [5, 38, 71, 58, 10], ⟨248, true, (14327/125000)⟩⟩]
def state0 : List Endpoint := [⟨248, true, (14327/125000)⟩, ⟨247, true, (120173/1000000)⟩, ⟨138, true, (100951/1000000)⟩, ⟨235, true, (71387/500000)⟩, ⟨356, true, (25599/200000)⟩, ⟨246, true, (120173/1000000)⟩, ⟨234, true, (54067/500000)⟩, ⟨29, true, (103239/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [74, 48, 0, 51, 20], ⟨148, true, (75283/250000)⟩⟩, ⟨.polynomial 9, [1, 48, 73, 49, 9], ⟨245, true, (293181/1000000)⟩⟩, ⟨.polynomial 10, [96, 51, 93, 59, 15], ⟨57, true, (1937/15625)⟩⟩, ⟨.polynomial 11, [6, 51, 1, 59, 16], ⟨258, true, (119271/1000000)⟩⟩, ⟨.polynomial 12, [7, 51, 74, 66, 24], ⟨359, true, (16507/125000)⟩⟩, ⟨.polynomial 13, [1, 52, 75, 53, 25], ⟨589, true, (16111/125000)⟩⟩, ⟨.polynomial 14, [102, 50, 89, 80, 31], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 15, [100, 45, 90, 65, 31], ⟨139, true, (100951/1000000)⟩⟩]
def state1 : List Endpoint := [⟨139, true, (100951/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨589, true, (16111/125000)⟩, ⟨359, true, (16507/125000)⟩, ⟨258, true, (119271/1000000)⟩, ⟨57, true, (1937/15625)⟩, ⟨245, true, (293181/1000000)⟩, ⟨148, true, (75283/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [80, 46, 1, 55, 24], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 17, [0, 104, 2, 98, 81, 94, 28], ⟨69, true, (47159/500000)⟩⟩, ⟨.polynomial 18, [65, 82, 44, 16, 2, 15, 29], ⟨369, true, (98951/1000000)⟩⟩, ⟨.polynomial 19, [48, 83, 5, 12, 47, 11, 31], ⟨789, true, (65717/500000)⟩⟩, ⟨.polynomial 20, [47, 84, 45, 17, 46, 12, 31], ⟨689, true, (24637/250000)⟩⟩, ⟨.polynomial 21, [64, 77, 59, 83, 63, 6, 31], ⟨156, true, (66427/500000)⟩⟩, ⟨.polynomial 22, [104, 71, 59, 108, 102, 72, 27], ⟨17, true, (196277/1000000)⟩⟩, ⟨.polynomial 23, [103, 10, 55, 109, 102, 72, 28], ⟨79, true, (72899/500000)⟩⟩]
def state2 : List Endpoint := [⟨79, true, (72899/500000)⟩, ⟨17, true, (196277/1000000)⟩, ⟨156, true, (66427/500000)⟩, ⟨689, true, (24637/250000)⟩, ⟨789, true, (65717/500000)⟩, ⟨369, true, (98951/1000000)⟩, ⟨69, true, (47159/500000)⟩, ⟨149, true, (97719/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [62, 73, 59, 74, 61, 20, 29], ⟨167, true, (139589/1000000)⟩⟩, ⟨.polynomial 25, [88, 9, 81, 75, 87, 72, 38], ⟨569, true, (14397/125000)⟩⟩, ⟨.polynomial 26, [92, 72, 17, 96, 18, 73, 33], ⟨346, true, (30833/250000)⟩⟩, ⟨.polynomial 27, [25, 5, 80, 90, 98, 69, 38], ⟨356, true, (151611/1000000)⟩⟩, ⟨.polynomial 28, [19, 91, 88, 70, 20, 6, 39], ⟨568, true, (138133/1000000)⟩⟩, ⟨.polynomial 29, [21, 57, 84, 70, 93, 58, 29], ⟨257, true, (145163/1000000)⟩⟩, ⟨.polynomial 30, [65, 16, 62, 1, 64, 59, 32], ⟨679, true, (21599/200000)⟩⟩, ⟨.polynomial 31, [29, 11, 95, 76, 99, 64, 34], ⟨278, true, (63353/500000)⟩⟩]
def state3 : List Endpoint := [⟨278, true, (63353/500000)⟩, ⟨679, true, (21599/200000)⟩, ⟨257, true, (145163/1000000)⟩, ⟨568, true, (138133/1000000)⟩, ⟨356, true, (151611/1000000)⟩, ⟨346, true, (30833/250000)⟩, ⟨569, true, (14397/125000)⟩, ⟨167, true, (139589/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [71, 0, 94, 65, 96, 61, 44], ⟨789, true, (148221/1000000)⟩⟩, ⟨.polynomial 33, [76, 78, 83, 66, 86, 62, 38], ⟨178, true, (82517/500000)⟩⟩, ⟨.polynomial 34, [121, 115, 31], ⟨24, true, (306173/1000000)⟩⟩, ⟨.polynomial 35, [119, 116, 8], ⟨34, true, (77333/250000)⟩⟩, ⟨.polynomial 36, [116, 25, 77], ⟨45, true, (19373/62500)⟩⟩, ⟨.polynomial 37, [117, 14, 74], ⟨14, true, (382277/1000000)⟩⟩, ⟨.polynomial 38, [118, 14, 70], ⟨49, true, (165899/500000)⟩⟩, ⟨.polynomial 39, [112, 21, 18], ⟨89, true, (142933/500000)⟩⟩]
def state4 : List Endpoint := [⟨89, true, (142933/500000)⟩, ⟨49, true, (165899/500000)⟩, ⟨14, true, (382277/1000000)⟩, ⟨45, true, (19373/62500)⟩, ⟨34, true, (77333/250000)⟩, ⟨24, true, (306173/1000000)⟩, ⟨178, true, (82517/500000)⟩, ⟨789, true, (148221/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨89, true, (142933/500000)⟩, ⟨49, true, (165899/500000)⟩, ⟨14, true, (382277/1000000)⟩, ⟨45, true, (19373/62500)⟩, ⟨34, true, (77333/250000)⟩, ⟨24, true, (306173/1000000)⟩, ⟨178, true, (82517/500000)⟩, ⟨789, true, (148221/1000000)⟩, ⟨679, true, (21599/200000)⟩, ⟨257, true, (145163/1000000)⟩, ⟨356, true, (151611/1000000)⟩, ⟨569, true, (14397/125000)⟩, ⟨167, true, (139589/1000000)⟩, ⟨17, true, (196277/1000000)⟩, ⟨156, true, (66427/500000)⟩, ⟨689, true, (24637/250000)⟩, ⟨369, true, (98951/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨139, true, (100951/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨248, true, (14327/125000)⟩, ⟨247, true, (120173/1000000)⟩, ⟨138, true, (100951/1000000)⟩, ⟨246, true, (120173/1000000)⟩, ⟨234, true, (54067/500000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 15, 17, 18, 19, 21, 23, 24, 25, 32, 33, 34, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 69, 70, 72, 73, 75, 77, 79, 80, 81, 83, 84, 85, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 100, 101, 103, 104, 106, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 124, 126, 127, 128, 130] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [80, 71, 16], ⟨239, true, (284951/1000000)⟩⟩, ⟨.polynomial 41, [22, 10, 61], ⟨245, true, (5599/15625)⟩⟩, ⟨.polynomial 42, [78, 77, 16], ⟨125, true, (159427/500000)⟩⟩, ⟨.polynomial 43, [79, 74, 14], ⟨259, true, (37647/125000)⟩⟩, ⟨.polynomial 44, [79, 77, 16], ⟨127, true, (325589/1000000)⟩⟩, ⟨.polynomial 45, [77, 76, 20], ⟨289, true, (71137/250000)⟩⟩, ⟨.polynomial 46, [63, 62, 18], ⟨146, true, (325589/1000000)⟩⟩, ⟨.polynomial 47, [63, 61, 15], ⟨469, true, (58799/200000)⟩⟩]
def state5 : List Endpoint := [⟨469, true, (58799/200000)⟩, ⟨146, true, (325589/1000000)⟩, ⟨289, true, (71137/250000)⟩, ⟨127, true, (325589/1000000)⟩, ⟨259, true, (37647/125000)⟩, ⟨125, true, (159427/500000)⟩, ⟨245, true, (5599/15625)⟩, ⟨239, true, (284951/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [63, 62, 15], ⟨489, true, (334221/1000000)⟩⟩, ⟨.polynomial 49, [5, 57], ⟨59, true, (24509/250000)⟩⟩, ⟨.polynomial 50, [12, 53], ⟨15, true, (31109/250000)⟩⟩, ⟨.polynomial 51, [], ⟨459, false, (249/1000)⟩⟩, ⟨.polynomial 52, [], ⟨19, false, (249/1000)⟩⟩, ⟨.polynomial 53, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [62, 90, 102, 107, 18, 38, 84], ⟨346, true, (158281/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [62, 0, 105, 106, 4, 81, 76], ⟨156, true, (158553/1000000)⟩⟩]
def state6 : List Endpoint := [⟨156, true, (158553/1000000)⟩, ⟨346, true, (158281/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨15, true, (31109/250000)⟩, ⟨59, true, (24509/250000)⟩, ⟨489, true, (334221/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [63, 1, 106, 107, 101, 34, 33], ⟨169, true, (94407/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [62, 81, 104, 108, 99, 80, 23], ⟨678, true, (129359/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [63, 82, 105, 109, 18, 80, 68], ⟨689, true, (120177/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [61, 76, 32, 108, 68, 5], ⟨27, false, (550313/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [62, 77, 33, 109, 25, 98], ⟨247, true, (123529/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [63, 78, 34, 110, 115, 57], ⟨127, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [64, 79, 35, 111, 47, 57, 41], ⟨279, false, (635231/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [63, 74, 106, 110, 118, 104, 102], ⟨236, true, (28993/250000)⟩⟩]
def state7 : List Endpoint := [⟨236, true, (28993/250000)⟩, ⟨279, false, (635231/1000000)⟩, ⟨127, false, (1297/2000)⟩, ⟨247, true, (123529/1000000)⟩, ⟨27, false, (550313/1000000)⟩, ⟨689, true, (120177/1000000)⟩, ⟨678, true, (129359/1000000)⟩, ⟨169, true, (94407/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [60, 17, 99, 47, 20, 82, 77], ⟨569, true, (17033/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [61, 82, 20, 4, 104, 92, 47], ⟨378, true, (2353/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [62, 83, 21, 5, 22, 84, 79], ⟨579, true, (7193/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [62, 19, 98, 50, 121, 29, 112], ⟨16, true, (123693/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [62, 12, 103, 104, 52, 98, 97], ⟨346, true, (8197/50000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [62, 4, 100, 105, 27, 106], ⟨246, true, (129971/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [63, 5, 101, 106, 66, 91, 47], ⟨146, false, (79083/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,8, true⟩, [64, 6, 102, 107, 51, 90, 22], ⟨468, true, (162041/1000000)⟩⟩]
def state8 : List Endpoint := [⟨468, true, (162041/1000000)⟩, ⟨146, false, (79083/125000)⟩, ⟨246, true, (129971/1000000)⟩, ⟨346, true, (8197/50000)⟩, ⟨16, true, (123693/1000000)⟩, ⟨579, true, (7193/62500)⟩, ⟨378, true, (2353/25000)⟩, ⟨569, true, (17033/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 4,9, true⟩, [65, 7, 103, 108, 67, 90], ⟨469, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [11, 45, 106, 108, 112, 55, 7], ⟨368, true, (943/10000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 5,7, true⟩, [65, 15, 105, 106, 43, 86, 7], ⟨567, true, (20499/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [65, 95, 100, 103, 127, 38], ⟨57, true, (2017/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [66, 96, 101, 104, 12, 6, 112], ⟨267, true, (102909/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [67, 97, 102, 105, 55, 54, 90], ⟨179, true, (47547/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,1, true⟩, [66, 90, 93, 98, 40, 27, 124], ⟨17, true, (206003/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [67, 91, 94, 99, 40, 29, 39], ⟨79, true, (181421/1000000)⟩⟩]
def state9 : List Endpoint := [⟨79, true, (181421/1000000)⟩, ⟨17, true, (206003/1000000)⟩, ⟨179, true, (47547/500000)⟩, ⟨267, true, (102909/1000000)⟩, ⟨57, true, (2017/15625)⟩, ⟨567, true, (20499/200000)⟩, ⟨368, true, (943/10000)⟩, ⟨469, false, (1297/2000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨79, true, (181421/1000000)⟩, ⟨17, true, (206003/1000000)⟩, ⟨179, true, (47547/500000)⟩, ⟨267, true, (102909/1000000)⟩, ⟨57, true, (2017/15625)⟩, ⟨567, true, (20499/200000)⟩, ⟨368, true, (943/10000)⟩, ⟨469, false, (1297/2000)⟩, ⟨468, true, (162041/1000000)⟩, ⟨146, false, (79083/125000)⟩, ⟨246, true, (129971/1000000)⟩, ⟨346, true, (8197/50000)⟩, ⟨16, true, (123693/1000000)⟩, ⟨579, true, (7193/62500)⟩, ⟨569, true, (17033/100000)⟩, ⟨236, true, (28993/250000)⟩, ⟨279, false, (635231/1000000)⟩, ⟨127, false, (1297/2000)⟩, ⟨247, true, (123529/1000000)⟩, ⟨27, false, (550313/1000000)⟩, ⟨689, true, (120177/1000000)⟩, ⟨678, true, (129359/1000000)⟩, ⟨169, true, (94407/1000000)⟩, ⟨156, true, (158553/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨489, true, (334221/1000000)⟩, ⟨469, true, (58799/200000)⟩, ⟨146, true, (325589/1000000)⟩, ⟨289, true, (71137/250000)⟩, ⟨259, true, (37647/125000)⟩, ⟨125, true, (159427/500000)⟩, ⟨239, true, (284951/1000000)⟩, ⟨789, true, (148221/1000000)⟩, ⟨257, true, (145163/1000000)⟩, ⟨356, true, (151611/1000000)⟩, ⟨369, true, (98951/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨248, true, (14327/125000)⟩, ⟨138, true, (100951/1000000)⟩, ⟨234, true, (54067/500000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 31, 32, 33, 34, 36, 37, 39, 47, 49, 50, 56, 57, 59, 60, 62, 64, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 109, 111, 114, 115, 116, 117, 118, 119, 123, 124, 125, 129, 130, 131, 132, 133, 134, 135] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 2,1, true⟩, [45, 66, 69, 74, 87, 32, 83], ⟨127, true, (368963/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [46, 67, 70, 75, 87, 32, 31], ⟨279, true, (18441/50000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [47, 68, 71, 76, 13, 38, 8], ⟨367, true, (119409/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [48, 69, 72, 77, 32, 26, 68], ⟨167, true, (4749/31250)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [49, 70, 73, 78, 32, 18, 24], ⟨679, true, (6579/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [14, 1, 75, 76, 85, 46, 11], ⟨378, true, (94359/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [13, 1, 74, 76, 48, 21, 39], ⟨237, true, (67307/500000)⟩⟩, ⟨.polynomial 54, [19, 32], ⟨69, true, (49913/500000)⟩⟩]
def state10 : List Endpoint := [⟨69, true, (49913/500000)⟩, ⟨237, true, (67307/500000)⟩, ⟨378, true, (94359/1000000)⟩, ⟨679, true, (6579/40000)⟩, ⟨167, true, (4749/31250)⟩, ⟨367, true, (119409/1000000)⟩, ⟨279, true, (18441/50000)⟩, ⟨127, true, (368963/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [95, 52], ⟨128, true, (289059/1000000)⟩⟩, ⟨.polynomial 56, [95, 52], ⟨289, true, (159641/500000)⟩⟩, ⟨.polynomial 57, [106, 103, 20], ⟨24, true, (315971/1000000)⟩⟩, ⟨.polynomial 58, [107, 101, 14], ⟨27, true, (288909/1000000)⟩⟩, ⟨.polynomial 59, [106, 105, 23], ⟨34, true, (17497/50000)⟩⟩, ⟨.polynomial 60, [107, 25, 90], ⟨13, true, (309693/1000000)⟩⟩, ⟨.polynomial 61, [108, 104, 11], ⟨37, true, (305409/1000000)⟩⟩, ⟨.polynomial 62, [107, 19, 89], ⟨45, true, (19693/62500)⟩⟩]
def state11 : List Endpoint := [⟨45, true, (19693/62500)⟩, ⟨37, true, (305409/1000000)⟩, ⟨13, true, (309693/1000000)⟩, ⟨34, true, (17497/50000)⟩, ⟨27, true, (288909/1000000)⟩, ⟨24, true, (315971/1000000)⟩, ⟨289, true, (159641/500000)⟩, ⟨128, true, (289059/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [108, 17, 87], ⟨14, true, (392003/1000000)⟩⟩, ⟨.polynomial 64, [110, 106, 25], ⟨48, true, (348041/1000000)⟩⟩, ⟨.polynomial 65, [110, 18, 86], ⟨49, true, (367421/1000000)⟩⟩, ⟨.polynomial 66, [109, 108, 40], ⟨78, true, (315359/1000000)⟩⟩, ⟨.polynomial 67, [109, 12, 40], ⟨89, true, (313003/1000000)⟩⟩, ⟨.polynomial 68, [36, 105, 98], ⟨123, true, (75493/250000)⟩⟩, ⟨.polynomial 69, [37, 104, 59], ⟨239, true, (307923/1000000)⟩⟩, ⟨.polynomial 70, [41, 58, 97], ⟨245, true, (90423/250000)⟩⟩]
def state12 : List Endpoint := [⟨245, true, (90423/250000)⟩, ⟨239, true, (307923/1000000)⟩, ⟨123, true, (75493/250000)⟩, ⟨89, true, (313003/1000000)⟩, ⟨78, true, (315359/1000000)⟩, ⟨49, true, (367421/1000000)⟩, ⟨48, true, (348041/1000000)⟩, ⟨14, true, (392003/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 71, [109, 106, 38], ⟨259, true, (35633/100000)⟩⟩, ⟨.polynomial 72, [99, 95, 30], ⟨456, true, (57699/200000)⟩⟩, ⟨.polynomial 73, [97, 96, 22], ⟨146, true, (21123/62500)⟩⟩, ⟨.polynomial 74, [97, 95, 22], ⟨469, true, (14019/40000)⟩⟩, ⟨.polynomial 0, [17, 67, 125, 114, 80], ⟨29, true, (27169/250000)⟩⟩, ⟨.polynomial 1, [7, 69, 117, 116, 77], ⟨234, true, (14811/125000)⟩⟩, ⟨.polynomial 75, [48, 112, 116, 33, 46], ⟨246, true, (65257/500000)⟩⟩, ⟨.polynomial 5, [9, 111, 119, 112, 86], ⟨138, true, (26047/250000)⟩⟩]
def state13 : List Endpoint := [⟨138, true, (26047/250000)⟩, ⟨246, true, (65257/500000)⟩, ⟨234, true, (14811/125000)⟩, ⟨29, true, (27169/250000)⟩, ⟨469, true, (14019/40000)⟩, ⟨146, true, (21123/62500)⟩, ⟨456, true, (57699/200000)⟩, ⟨259, true, (35633/100000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 6, [21, 103, 124, 119, 90], ⟨247, true, (124739/1000000)⟩⟩, ⟨.polynomial 76, [20, 104, 125, 114, 91], ⟨347, true, (24311/250000)⟩⟩, ⟨.polynomial 7, [4, 61, 120, 114, 80], ⟨248, true, (12603/100000)⟩⟩, ⟨.polynomial 14, [132, 73, 126, 122, 93], ⟨129, true, (97783/1000000)⟩⟩, ⟨.polynomial 15, [22, 103, 127, 115, 93], ⟨139, true, (26319/250000)⟩⟩, ⟨.polynomial 16, [123, 104, 1, 109, 86], ⟨149, true, (97791/1000000)⟩⟩, ⟨.polynomial 77, [115, 20, 44, 21, 6, 131, 100], ⟨168, true, (11799/125000)⟩⟩, ⟨.polynomial 17, [1, 135, 3, 132, 125, 51, 91], ⟨69, true, (11869/100000)⟩⟩]
def state14 : List Endpoint := [⟨69, true, (11869/100000)⟩, ⟨168, true, (11799/125000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨139, true, (26319/250000)⟩, ⟨129, true, (97783/1000000)⟩, ⟨248, true, (12603/100000)⟩, ⟨347, true, (24311/250000)⟩, ⟨247, true, (124739/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨69, true, (11869/100000)⟩, ⟨168, true, (11799/125000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨139, true, (26319/250000)⟩, ⟨129, true, (97783/1000000)⟩, ⟨248, true, (12603/100000)⟩, ⟨347, true, (24311/250000)⟩, ⟨247, true, (124739/1000000)⟩, ⟨138, true, (26047/250000)⟩, ⟨246, true, (65257/500000)⟩, ⟨234, true, (14811/125000)⟩, ⟨29, true, (27169/250000)⟩, ⟨469, true, (14019/40000)⟩, ⟨146, true, (21123/62500)⟩, ⟨456, true, (57699/200000)⟩, ⟨259, true, (35633/100000)⟩, ⟨245, true, (90423/250000)⟩, ⟨239, true, (307923/1000000)⟩, ⟨123, true, (75493/250000)⟩, ⟨89, true, (313003/1000000)⟩, ⟨78, true, (315359/1000000)⟩, ⟨49, true, (367421/1000000)⟩, ⟨48, true, (348041/1000000)⟩, ⟨14, true, (392003/1000000)⟩, ⟨45, true, (19693/62500)⟩, ⟨37, true, (305409/1000000)⟩, ⟨27, true, (288909/1000000)⟩, ⟨24, true, (315971/1000000)⟩, ⟨289, true, (159641/500000)⟩, ⟨128, true, (289059/1000000)⟩, ⟨237, true, (67307/500000)⟩, ⟨378, true, (94359/1000000)⟩, ⟨279, true, (18441/50000)⟩, ⟨127, true, (368963/1000000)⟩, ⟨179, true, (47547/500000)⟩, ⟨267, true, (102909/1000000)⟩, ⟨346, true, (8197/50000)⟩, ⟨16, true, (123693/1000000)⟩, ⟨579, true, (7193/62500)⟩, ⟨236, true, (28993/250000)⟩, ⟨279, false, (635231/1000000)⟩, ⟨127, false, (1297/2000)⟩, ⟨27, false, (550313/1000000)⟩, ⟨689, true, (120177/1000000)⟩, ⟨169, true, (94407/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨789, true, (148221/1000000)⟩, ⟨257, true, (145163/1000000)⟩, ⟨356, true, (151611/1000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 33, 34, 38, 39, 42, 43, 51, 52, 53, 55, 56, 57, 59, 60, 62, 64, 66, 74, 75, 76, 83, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 78, [24, 86, 14, 11, 96, 15, 56], ⟨56, true, (10701/100000)⟩⟩, ⟨.polynomial 21, [80, 87, 14, 16, 15, 5, 57], ⟨156, true, (182687/1000000)⟩⟩, ⟨.polynomial 22, [25, 84, 77, 100, 97, 85, 55], ⟨17, true, (107479/500000)⟩⟩, ⟨.polynomial 24, [16, 85, 77, 86, 78, 52, 56], ⟨167, true, (3831/25000)⟩⟩, ⟨.polynomial 79, [6, 43, 8, 40, 93, 85, 61], ⟨369, true, (20973/200000)⟩⟩, ⟨.polynomial 80, [81, 35, 20, 11, 94, 87, 63], ⟨379, true, (161901/1000000)⟩⟩, ⟨.polynomial 27, [16, 4, 91, 94, 24, 20, 63], ⟨356, true, (170501/1000000)⟩⟩, ⟨.polynomial 81, [29, 45, 26, 85, 28, 77, 57], ⟨57, true, (148301/1000000)⟩⟩]
def state15 : List Endpoint := [⟨57, true, (148301/1000000)⟩, ⟨356, true, (170501/1000000)⟩, ⟨379, true, (161901/1000000)⟩, ⟨369, true, (20973/200000)⟩, ⟨167, true, (3831/25000)⟩, ⟨17, true, (107479/500000)⟩, ⟨156, true, (182687/1000000)⟩, ⟨56, true, (10701/100000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 82, [98, 46, 10, 56, 12, 86, 64], ⟨157, true, (1839/15625)⟩⟩, ⟨.polynomial 29, [14, 47, 37, 87, 98, 79, 59], ⟨257, true, (78029/500000)⟩⟩, ⟨.polynomial 83, [37, 81, 33, 25, 55, 56, 67], ⟨59, true, (122153/1000000)⟩⟩, ⟨.polynomial 84, [27, 55, 87, 98, 26, 24, 67], ⟨156, true, (186223/1000000)⟩⟩, ⟨.polynomial 31, [22, 59, 101, 43, 29, 85, 64], ⟨278, true, (135157/1000000)⟩⟩, ⟨.polynomial 32, [89, 0, 28, 86, 102, 83, 71], ⟨789, true, (159783/1000000)⟩⟩, ⟨.polynomial 85, [41, 48, 37, 46, 114, 86, 71], ⟨79, true, (209099/1000000)⟩⟩, ⟨.polynomial 34, [114, 111, 24], ⟨24, true, (158257/500000)⟩⟩]
def state16 : List Endpoint := [⟨24, true, (158257/500000)⟩, ⟨79, true, (209099/1000000)⟩, ⟨789, true, (159783/1000000)⟩, ⟨278, true, (135157/1000000)⟩, ⟨156, true, (186223/1000000)⟩, ⟨59, true, (122153/1000000)⟩, ⟨257, true, (78029/500000)⟩, ⟨157, true, (1839/15625)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 36, [111, 8, 94], ⟨45, true, (334301/1000000)⟩⟩, ⟨.polynomial 37, [112, 14, 92], ⟨14, true, (200479/500000)⟩⟩, ⟨.polynomial 38, [113, 3, 90], ⟨49, true, (395099/1000000)⟩⟩, ⟨.polynomial 39, [111, 19, 62], ⟨89, true, (331867/1000000)⟩⟩, ⟨.polynomial 40, [59, 106, 15], ⟨239, true, (313837/1000000)⟩⟩, ⟨.polynomial 41, [28, 11, 99], ⟨245, true, (373797/1000000)⟩⟩, ⟨.polynomial 86, [0, 78, 68], ⟨259, false, (375849/500000)⟩⟩, ⟨.polynomial 42, [111, 110, 11], ⟨125, true, (372223/1000000)⟩⟩]
def state17 : List Endpoint := [⟨125, true, (372223/1000000)⟩, ⟨259, false, (375849/500000)⟩, ⟨245, true, (373797/1000000)⟩, ⟨239, true, (313837/1000000)⟩, ⟨89, true, (331867/1000000)⟩, ⟨49, true, (395099/1000000)⟩, ⟨14, true, (200479/500000)⟩, ⟨45, true, (334301/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 87, [30, 106, 102], ⟨345, true, (70811/250000)⟩⟩, ⟨.polynomial 88, [31, 19, 97], ⟨349, true, (70429/200000)⟩⟩, ⟨.polynomial 46, [101, 100, 22], ⟨146, true, (8481/25000)⟩⟩, ⟨.polynomial 48, [100, 99, 13], ⟨489, true, (345783/1000000)⟩⟩, ⟨.polynomial 89, [48, 70], ⟨278, true, (72857/500000)⟩⟩, ⟨.polynomial 90, [55, 69], ⟨29, true, (109511/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [98, 118, 29, 129, 55, 60, 112], ⟨367, true, (64041/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,8, true⟩, [99, 119, 30, 130, 53, 36, 108], ⟨468, true, (17657/100000)⟩⟩]
def state18 : List Endpoint := [⟨468, true, (17657/100000)⟩, ⟨367, true, (64041/500000)⟩, ⟨29, true, (109511/1000000)⟩, ⟨278, true, (72857/500000)⟩, ⟨489, true, (345783/1000000)⟩, ⟨146, true, (8481/25000)⟩, ⟨349, true, (70429/200000)⟩, ⟨345, true, (70811/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 7,8, true⟩, [98, 25, 31, 129, 52, 63, 102], ⟨678, true, (6821/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [98, 114, 70, 130, 13, 113, 102], ⟨689, true, (126659/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [98, 3, 127, 131, 128, 37, 68], ⟨169, true, (47473/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [98, 110, 32, 130, 19, 125], ⟨247, true, (62403/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [99, 111, 33, 131, 6, 92, 40], ⟨279, false, (39649/62500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [98, 38, 129, 74, 138, 55, 128], ⟨236, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [97, 119, 125, 0, 28, 120, 29], ⟨567, true, (106331/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [96, 12, 126, 48, 54, 115, 110], ⟨569, true, (194919/1000000)⟩⟩]
def state19 : List Endpoint := [⟨569, true, (194919/1000000)⟩, ⟨567, true, (106331/1000000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨279, false, (39649/62500)⟩, ⟨247, true, (62403/500000)⟩, ⟨169, true, (47473/500000)⟩, ⟨689, true, (126659/1000000)⟩, ⟨678, true, (6821/50000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨569, true, (194919/1000000)⟩, ⟨567, true, (106331/1000000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨279, false, (39649/62500)⟩, ⟨247, true, (62403/500000)⟩, ⟨169, true, (47473/500000)⟩, ⟨689, true, (126659/1000000)⟩, ⟨678, true, (6821/50000)⟩, ⟨468, true, (17657/100000)⟩, ⟨367, true, (64041/500000)⟩, ⟨29, true, (109511/1000000)⟩, ⟨278, true, (72857/500000)⟩, ⟨489, true, (345783/1000000)⟩, ⟨146, true, (8481/25000)⟩, ⟨349, true, (70429/200000)⟩, ⟨345, true, (70811/250000)⟩, ⟨125, true, (372223/1000000)⟩, ⟨259, false, (375849/500000)⟩, ⟨245, true, (373797/1000000)⟩, ⟨239, true, (313837/1000000)⟩, ⟨89, true, (331867/1000000)⟩, ⟨49, true, (395099/1000000)⟩, ⟨14, true, (200479/500000)⟩, ⟨45, true, (334301/1000000)⟩, ⟨156, true, (186223/1000000)⟩, ⟨59, true, (122153/1000000)⟩, ⟨257, true, (78029/500000)⟩, ⟨369, true, (20973/200000)⟩, ⟨167, true, (3831/25000)⟩, ⟨69, true, (11869/100000)⟩, ⟨168, true, (11799/125000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨139, true, (26319/250000)⟩, ⟨248, true, (12603/100000)⟩, ⟨347, true, (24311/250000)⟩, ⟨138, true, (26047/250000)⟩, ⟨246, true, (65257/500000)⟩, ⟨234, true, (14811/125000)⟩, ⟨469, true, (14019/40000)⟩, ⟨259, true, (35633/100000)⟩, ⟨289, true, (159641/500000)⟩, ⟨128, true, (289059/1000000)⟩, ⟨279, true, (18441/50000)⟩, ⟨127, true, (368963/1000000)⟩, ⟨267, true, (102909/1000000)⟩, ⟨127, false, (1297/2000)⟩, ⟨27, false, (550313/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 28, 29, 30, 35, 36, 40, 41, 42, 43, 45, 46, 48, 49, 50, 52, 55, 68, 69, 72, 73, 75, 81, 82, 85, 86, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 139, 140, 141] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [56, 74, 43, 4, 89, 82, 35], ⟨378, true, (94593/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [57, 75, 44, 5, 40, 76, 71], ⟨579, true, (6047/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [57, 40, 86, 38, 99, 24, 94], ⟨16, true, (5027/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [58, 74, 45, 7, 100, 25, 95], ⟨17, true, (44517/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [58, 28, 89, 90, 41, 19, 87], ⟨346, true, (172457/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [22, 5, 89, 91, 23, 92], ⟨246, true, (132107/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [23, 6, 90, 92, 62, 84, 37], ⟨146, false, (158059/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,9, true⟩, [24, 7, 91, 93, 62, 82], ⟨469, false, (648109/1000000)⟩⟩]
def state20 : List Endpoint := [⟨469, false, (648109/1000000)⟩, ⟨146, false, (158059/250000)⟩, ⟨246, true, (132107/1000000)⟩, ⟨346, true, (172457/1000000)⟩, ⟨17, true, (44517/200000)⟩, ⟨16, true, (5027/40000)⟩, ⟨579, true, (6047/50000)⟩, ⟨378, true, (94593/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [53, 36, 52, 93, 97, 43, 7], ⟨368, true, (95003/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [61, 86, 89, 43, 11, 3, 95], ⟨267, true, (103731/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [62, 87, 90, 44, 42, 41, 80], ⟨179, true, (95821/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [61, 80, 83, 88, 32, 36, 31], ⟨79, true, (13601/62500)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,1, true⟩, [62, 81, 84, 89, 100, 28, 53], ⟨127, true, (385599/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [63, 82, 85, 90, 100, 52, 53], ⟨279, true, (400723/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [64, 83, 86, 91, 27, 38, 44], ⟨167, true, (80491/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [65, 84, 87, 92, 53, 15, 21], ⟨679, true, (184427/1000000)⟩⟩]
def state21 : List Endpoint := [⟨679, true, (184427/1000000)⟩, ⟨167, true, (80491/500000)⟩, ⟨279, true, (400723/1000000)⟩, ⟨127, true, (385599/1000000)⟩, ⟨79, true, (13601/62500)⟩, ⟨179, true, (95821/1000000)⟩, ⟨267, true, (103731/1000000)⟩, ⟨368, true, (95003/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [9, 1, 89, 90, 98, 51, 7], ⟨378, true, (4747/50000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [9, 1, 88, 90, 54, 19, 36], ⟨237, true, (29313/200000)⟩⟩, ⟨.polynomial 57, [114, 112, 12], ⟨24, true, (318107/1000000)⟩⟩, ⟨.polynomial 58, [115, 110, 9], ⟨27, true, (289731/1000000)⟩⟩, ⟨.polynomial 59, [115, 114, 15], ⟨34, true, (358457/1000000)⟩⟩, ⟨.polynomial 60, [116, 18, 100], ⟨13, true, (12467/40000)⟩⟩, ⟨.polynomial 61, [117, 113, 31], ⟨37, true, (157041/500000)⟩⟩, ⟨.polynomial 63, [116, 19, 97], ⟨14, true, (81717/200000)⟩⟩]
def state22 : List Endpoint := [⟨14, true, (81717/200000)⟩, ⟨37, true, (157041/500000)⟩, ⟨13, true, (12467/40000)⟩, ⟨34, true, (358457/1000000)⟩, ⟨27, true, (289731/1000000)⟩, ⟨24, true, (318107/1000000)⟩, ⟨237, true, (29313/200000)⟩, ⟨378, true, (4747/50000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 64, [118, 114, 32], ⟨48, true, (36257/100000)⟩⟩, ⟨.polynomial 65, [118, 13, 96], ⟨49, true, (12613/31250)⟩⟩, ⟨.polynomial 66, [117, 116, 33], ⟨78, true, (16121/50000)⟩⟩, ⟨.polynomial 67, [117, 56, 33], ⟨89, true, (338349/1000000)⟩⟩, ⟨.polynomial 68, [30, 113, 107], ⟨123, true, (304809/1000000)⟩⟩, ⟨.polynomial 69, [31, 113, 56], ⟨239, true, (158337/500000)⟩⟩, ⟨.polynomial 70, [34, 56, 107], ⟨245, true, (46733/125000)⟩⟩, ⟨.polynomial 71, [117, 115, 31], ⟨259, true, (380919/1000000)⟩⟩]
def state23 : List Endpoint := [⟨259, true, (380919/1000000)⟩, ⟨245, true, (46733/125000)⟩, ⟨239, true, (158337/500000)⟩, ⟨123, true, (304809/1000000)⟩, ⟨89, true, (338349/1000000)⟩, ⟨78, true, (16121/50000)⟩, ⟨49, true, (12613/31250)⟩, ⟨48, true, (36257/100000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨259, true, (380919/1000000)⟩, ⟨245, true, (46733/125000)⟩, ⟨239, true, (158337/500000)⟩, ⟨123, true, (304809/1000000)⟩, ⟨89, true, (338349/1000000)⟩, ⟨78, true, (16121/50000)⟩, ⟨49, true, (12613/31250)⟩, ⟨48, true, (36257/100000)⟩, ⟨14, true, (81717/200000)⟩, ⟨37, true, (157041/500000)⟩, ⟨13, true, (12467/40000)⟩, ⟨34, true, (358457/1000000)⟩, ⟨27, true, (289731/1000000)⟩, ⟨24, true, (318107/1000000)⟩, ⟨237, true, (29313/200000)⟩, ⟨378, true, (4747/50000)⟩, ⟨679, true, (184427/1000000)⟩, ⟨167, true, (80491/500000)⟩, ⟨279, true, (400723/1000000)⟩, ⟨127, true, (385599/1000000)⟩, ⟨179, true, (95821/1000000)⟩, ⟨267, true, (103731/1000000)⟩, ⟨368, true, (95003/1000000)⟩, ⟨346, true, (172457/1000000)⟩, ⟨17, true, (44517/200000)⟩, ⟨16, true, (5027/40000)⟩, ⟨579, true, (6047/50000)⟩, ⟨567, true, (106331/1000000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨279, false, (39649/62500)⟩, ⟨169, true, (47473/500000)⟩, ⟨689, true, (126659/1000000)⟩, ⟨29, true, (109511/1000000)⟩, ⟨278, true, (72857/500000)⟩, ⟨489, true, (345783/1000000)⟩, ⟨349, true, (70429/200000)⟩, ⟨259, false, (375849/500000)⟩, ⟨45, true, (334301/1000000)⟩, ⟨257, true, (78029/500000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨248, true, (12603/100000)⟩, ⟨289, true, (159641/500000)⟩, ⟨128, true, (289059/1000000)⟩, ⟨127, false, (1297/2000)⟩, ⟨27, false, (550313/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 27, 28, 29, 30, 33, 34, 35, 37, 38, 42, 43, 44, 46, 49, 55, 58, 63, 65, 72, 73, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 72, [74, 70, 27], ⟨456, true, (292331/1000000)⟩⟩, ⟨.polynomial 73, [72, 71, 18], ⟨146, true, (173491/500000)⟩⟩, ⟨.polynomial 74, [72, 70, 18], ⟨469, true, (370427/1000000)⟩⟩, ⟨.polynomial 1, [6, 43, 89, 88, 54], ⟨234, true, (61517/500000)⟩⟩, ⟨.polynomial 2, [5, 85, 88, 87, 40], ⟨246, true, (33029/250000)⟩⟩, ⟨.polynomial 5, [8, 84, 91, 85, 61], ⟨138, true, (26147/250000)⟩⟩, ⟨.polynomial 91, [92, 41, 8, 85, 62], ⟨389, true, (23561/250000)⟩⟩, ⟨.polynomial 6, [20, 78, 97, 92, 66], ⟨247, true, (125003/1000000)⟩⟩]
def state24 : List Endpoint := [⟨247, true, (125003/1000000)⟩, ⟨389, true, (23561/250000)⟩, ⟨138, true, (26147/250000)⟩, ⟨246, true, (33029/250000)⟩, ⟨234, true, (61517/500000)⟩, ⟨469, true, (370427/1000000)⟩, ⟨146, true, (173491/500000)⟩, ⟨456, true, (292331/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 76, [19, 79, 98, 88, 67], ⟨347, true, (12287/125000)⟩⟩, ⟨.polynomial 7, [5, 43, 93, 88, 58], ⟨248, true, (129591/1000000)⟩⟩, ⟨.polynomial 14, [104, 49, 99, 95, 69], ⟨129, true, (1528/15625)⟩⟩, ⟨.polynomial 15, [21, 78, 100, 89, 69], ⟨139, true, (21111/200000)⟩⟩, ⟨.polynomial 16, [96, 79, 1, 84, 48], ⟨149, true, (2449/25000)⟩⟩, ⟨.polynomial 77, [89, 20, 35, 21, 7, 104, 76], ⟨168, true, (98261/1000000)⟩⟩, ⟨.polynomial 17, [1, 107, 3, 105, 98, 39, 67], ⟨69, true, (60139/500000)⟩⟩, ⟨.polynomial 78, [52, 96, 14, 47, 106, 15, 67], ⟨56, true, (28103/250000)⟩⟩]
def state25 : List Endpoint := [⟨56, true, (28103/250000)⟩, ⟨69, true, (60139/500000)⟩, ⟨168, true, (98261/1000000)⟩, ⟨149, true, (2449/25000)⟩, ⟨139, true, (21111/200000)⟩, ⟨129, true, (1528/15625)⟩, ⟨248, true, (129591/1000000)⟩, ⟨347, true, (12287/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 21, [91, 97, 14, 16, 15, 5, 68], ⟨156, true, (49129/250000)⟩⟩, ⟨.polynomial 79, [4, 45, 6, 40, 101, 93, 70], ⟨369, true, (26539/250000)⟩⟩, ⟨.polynomial 80, [90, 32, 18, 9, 102, 95, 72], ⟨379, true, (83779/500000)⟩⟩, ⟨.polynomial 27, [15, 2, 99, 102, 22, 18, 72], ⟨356, true, (175657/1000000)⟩⟩, ⟨.polynomial 81, [27, 46, 24, 94, 26, 86, 67], ⟨57, true, (4049/25000)⟩⟩, ⟨.polynomial 82, [106, 47, 8, 59, 10, 95, 73], ⟨157, true, (15447/125000)⟩⟩, ⟨.polynomial 29, [12, 48, 63, 96, 106, 88, 69], ⟨257, true, (31547/200000)⟩⟩, ⟨.polynomial 83, [36, 90, 31, 23, 68, 69, 76], ⟨59, true, (140583/1000000)⟩⟩]
def state26 : List Endpoint := [⟨59, true, (140583/1000000)⟩, ⟨257, true, (31547/200000)⟩, ⟨157, true, (15447/125000)⟩, ⟨57, true, (4049/25000)⟩, ⟨356, true, (175657/1000000)⟩, ⟨379, true, (83779/500000)⟩, ⟨369, true, (26539/250000)⟩, ⟨156, true, (49129/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 84, [25, 54, 96, 106, 24, 22, 76], ⟨156, true, (100581/500000)⟩⟩, ⟨.polynomial 32, [97, 58, 25, 94, 109, 91, 79], ⟨789, true, (4113/25000)⟩⟩, ⟨.polynomial 85, [39, 46, 34, 44, 120, 94, 79], ⟨79, true, (57861/250000)⟩⟩, ⟨.polynomial 34, [120, 118, 22], ⟨24, true, (79529/250000)⟩⟩, ⟨.polynomial 36, [118, 7, 102], ⟨45, true, (8699/25000)⟩⟩, ⟨.polynomial 38, [119, 2, 97], ⟨49, true, (104361/250000)⟩⟩, ⟨.polynomial 39, [117, 15, 61], ⟨89, true, (339937/1000000)⟩⟩, ⟨.polynomial 40, [59, 112, 13], ⟨239, true, (63593/200000)⟩⟩]
def state27 : List Endpoint := [⟨239, true, (63593/200000)⟩, ⟨89, true, (339937/1000000)⟩, ⟨49, true, (104361/250000)⟩, ⟨45, true, (8699/25000)⟩, ⟨24, true, (79529/250000)⟩, ⟨79, true, (57861/250000)⟩, ⟨789, true, (4113/25000)⟩, ⟨156, true, (100581/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 41, [24, 9, 106], ⟨245, true, (187869/500000)⟩⟩, ⟨.polynomial 86, [0, 85, 79], ⟨259, false, (749757/1000000)⟩⟩, ⟨.polynomial 42, [117, 116, 9], ⟨125, true, (193581/500000)⟩⟩, ⟨.polynomial 87, [26, 112, 109], ⟨345, true, (35537/125000)⟩⟩, ⟨.polynomial 88, [27, 17, 104], ⟨349, true, (179427/500000)⟩⟩, ⟨.polynomial 48, [106, 105, 11], ⟨489, true, (8763/25000)⟩⟩, ⟨.polynomial 89, [43, 82], ⟨278, true, (148977/1000000)⟩⟩, ⟨.polynomial 90, [51, 68], ⟨29, true, (55031/500000)⟩⟩]
def state28 : List Endpoint := [⟨29, true, (55031/500000)⟩, ⟨278, true, (148977/1000000)⟩, ⟨489, true, (8763/25000)⟩, ⟨349, true, (179427/500000)⟩, ⟨345, true, (35537/125000)⟩, ⟨125, true, (193581/500000)⟩, ⟨259, false, (749757/1000000)⟩, ⟨245, true, (187869/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨29, true, (55031/500000)⟩, ⟨278, true, (148977/1000000)⟩, ⟨489, true, (8763/25000)⟩, ⟨349, true, (179427/500000)⟩, ⟨345, true, (35537/125000)⟩, ⟨125, true, (193581/500000)⟩, ⟨259, false, (749757/1000000)⟩, ⟨245, true, (187869/500000)⟩, ⟨239, true, (63593/200000)⟩, ⟨89, true, (339937/1000000)⟩, ⟨49, true, (104361/250000)⟩, ⟨45, true, (8699/25000)⟩, ⟨24, true, (79529/250000)⟩, ⟨156, true, (100581/500000)⟩, ⟨59, true, (140583/1000000)⟩, ⟨257, true, (31547/200000)⟩, ⟨157, true, (15447/125000)⟩, ⟨356, true, (175657/1000000)⟩, ⟨369, true, (26539/250000)⟩, ⟨56, true, (28103/250000)⟩, ⟨69, true, (60139/500000)⟩, ⟨168, true, (98261/1000000)⟩, ⟨149, true, (2449/25000)⟩, ⟨139, true, (21111/200000)⟩, ⟨129, true, (1528/15625)⟩, ⟨248, true, (129591/1000000)⟩, ⟨347, true, (12287/125000)⟩, ⟨389, true, (23561/250000)⟩, ⟨138, true, (26147/250000)⟩, ⟨246, true, (33029/250000)⟩, ⟨234, true, (61517/500000)⟩, ⟨469, true, (370427/1000000)⟩, ⟨146, true, (173491/500000)⟩, ⟨259, true, (380919/1000000)⟩, ⟨123, true, (304809/1000000)⟩, ⟨78, true, (16121/50000)⟩, ⟨48, true, (36257/100000)⟩, ⟨14, true, (81717/200000)⟩, ⟨37, true, (157041/500000)⟩, ⟨34, true, (358457/1000000)⟩, ⟨237, true, (29313/200000)⟩, ⟨378, true, (4747/50000)⟩, ⟨167, true, (80491/500000)⟩, ⟨279, true, (400723/1000000)⟩, ⟨127, true, (385599/1000000)⟩, ⟨179, true, (95821/1000000)⟩, ⟨267, true, (103731/1000000)⟩, ⟨17, true, (44517/200000)⟩, ⟨16, true, (5027/40000)⟩, ⟨289, true, (159641/500000)⟩, ⟨128, true, (289059/1000000)⟩, ⟨127, false, (1297/2000)⟩, ⟨27, false, (550313/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 20, 22, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 43, 45, 47, 48, 49, 51, 54, 55, 57, 58, 59, 60, 61, 64, 65, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [72, 91, 19, 101, 39, 30, 4], ⟨346, true, (353/2000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [73, 92, 20, 102, 39, 41, 86], ⟨367, true, (32881/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,8, true⟩, [74, 93, 21, 103, 38, 27, 83], ⟨468, true, (18113/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 7,8, true⟩, [73, 20, 22, 103, 38, 44, 77], ⟨678, true, (69613/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [73, 88, 52, 104, 13, 31, 77], ⟨689, true, (128033/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [73, 3, 101, 105, 102, 28, 50], ⟨169, true, (47541/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [73, 85, 53, 104, 18, 99], ⟨247, true, (31251/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [74, 86, 54, 105, 7, 67, 31], ⟨279, false, (126863/200000)⟩⟩]
def state29 : List Endpoint := [⟨279, false, (126863/200000)⟩, ⟨247, true, (31251/250000)⟩, ⟨169, true, (47541/500000)⟩, ⟨689, true, (128033/1000000)⟩, ⟨678, true, (69613/500000)⟩, ⟨468, true, (18113/100000)⟩, ⟨367, true, (32881/250000)⟩, ⟨346, true, (353/2000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [73, 29, 103, 56, 111, 42, 102], ⟨236, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [72, 93, 99, 0, 24, 94, 25], ⟨567, true, (53821/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [71, 42, 100, 39, 43, 90, 85], ⟨569, true, (206979/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [72, 90, 55, 4, 44, 91, 86], ⟨579, true, (123549/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [72, 43, 101, 41, 114, 49, 109], ⟨16, true, (25297/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [73, 89, 56, 6, 115, 50, 110], ⟨17, true, (237281/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [20, 3, 103, 105, 21, 106], ⟨246, true, (13269/100000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [21, 4, 104, 106, 76, 98, 37], ⟨146, false, (631583/1000000)⟩⟩]
def state30 : List Endpoint := [⟨146, false, (631583/1000000)⟩, ⟨246, true, (13269/100000)⟩, ⟨17, true, (237281/1000000)⟩, ⟨16, true, (25297/200000)⟩, ⟨579, true, (123549/1000000)⟩, ⟨569, true, (206979/1000000)⟩, ⟨567, true, (53821/500000)⟩, ⟨236, true, (2979/25000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 4,9, true⟩, [22, 5, 105, 107, 76, 96], ⟨469, false, (323759/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [68, 59, 63, 107, 111, 45, 58], ⟨368, true, (95131/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [76, 100, 103, 44, 9, 3, 109], ⟨267, true, (20777/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [77, 101, 104, 45, 42, 41, 94], ⟨179, true, (19179/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [76, 94, 97, 102, 30, 34, 29], ⟨79, true, (234771/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,1, true⟩, [77, 95, 98, 103, 114, 26, 71], ⟨127, true, (194277/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [78, 96, 99, 104, 114, 55, 71], ⟨279, true, (202793/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [79, 97, 100, 105, 55, 36, 44], ⟨167, true, (83903/500000)⟩⟩]
def state31 : List Endpoint := [⟨167, true, (83903/500000)⟩, ⟨279, true, (202793/500000)⟩, ⟨127, true, (194277/500000)⟩, ⟨79, true, (234771/1000000)⟩, ⟨179, true, (19179/200000)⟩, ⟨267, true, (20777/200000)⟩, ⟨368, true, (95131/1000000)⟩, ⟨469, false, (323759/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨167, true, (83903/500000)⟩, ⟨279, true, (202793/500000)⟩, ⟨127, true, (194277/500000)⟩, ⟨79, true, (234771/1000000)⟩, ⟨179, true, (19179/200000)⟩, ⟨267, true, (20777/200000)⟩, ⟨368, true, (95131/1000000)⟩, ⟨469, false, (323759/500000)⟩, ⟨146, false, (631583/1000000)⟩, ⟨246, true, (13269/100000)⟩, ⟨17, true, (237281/1000000)⟩, ⟨16, true, (25297/200000)⟩, ⟨579, true, (123549/1000000)⟩, ⟨569, true, (206979/1000000)⟩, ⟨567, true, (53821/500000)⟩, ⟨236, true, (2979/25000)⟩, ⟨279, false, (126863/200000)⟩, ⟨247, true, (31251/250000)⟩, ⟨169, true, (47541/500000)⟩, ⟨689, true, (128033/1000000)⟩, ⟨678, true, (69613/500000)⟩, ⟨468, true, (18113/100000)⟩, ⟨367, true, (32881/250000)⟩, ⟨346, true, (353/2000)⟩, ⟨29, true, (55031/500000)⟩, ⟨278, true, (148977/1000000)⟩, ⟨489, true, (8763/25000)⟩, ⟨349, true, (179427/500000)⟩, ⟨259, false, (749757/1000000)⟩, ⟨239, true, (63593/200000)⟩, ⟨45, true, (8699/25000)⟩, ⟨257, true, (31547/200000)⟩, ⟨369, true, (26539/250000)⟩, ⟨69, true, (60139/500000)⟩, ⟨149, true, (2449/25000)⟩, ⟨248, true, (129591/1000000)⟩, ⟨138, true, (26147/250000)⟩, ⟨234, true, (61517/500000)⟩, ⟨469, true, (370427/1000000)⟩, ⟨289, true, (159641/500000)⟩, ⟨128, true, (289059/1000000)⟩, ⟨127, false, (1297/2000)⟩, ⟨27, false, (550313/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 32, 35, 39, 42, 44, 46, 49, 52, 54, 55, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [46, 64, 67, 72, 38, 13, 19], ⟨679, true, (191589/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [9, 1, 69, 70, 78, 37, 7], ⟨378, true, (4751/50000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [9, 1, 68, 70, 39, 17, 31], ⟨237, true, (148859/1000000)⟩⟩, ⟨.polynomial 57, [94, 92, 12], ⟨24, true, (31869/100000)⟩⟩, ⟨.polynomial 58, [95, 90, 9], ⟨27, true, (57977/200000)⟩⟩, ⟨.polynomial 59, [95, 94, 28], ⟨34, true, (29/80)⟩⟩, ⟨.polynomial 60, [96, 17, 80], ⟨13, true, (62497/200000)⟩⟩, ⟨.polynomial 61, [97, 93, 29], ⟨37, true, (79381/250000)⟩⟩]
def state32 : List Endpoint := [⟨37, true, (79381/250000)⟩, ⟨13, true, (62497/200000)⟩, ⟨34, true, (29/80)⟩, ⟨27, true, (57977/200000)⟩, ⟨24, true, (31869/100000)⟩, ⟨237, true, (148859/1000000)⟩, ⟨378, true, (4751/50000)⟩, ⟨679, true, (191589/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 63, [96, 18, 77], ⟨14, true, (423281/1000000)⟩⟩, ⟨.polynomial 64, [98, 94, 30], ⟨48, true, (36713/100000)⟩⟩, ⟨.polynomial 65, [98, 13, 76], ⟨49, true, (420771/1000000)⟩⟩, ⟨.polynomial 66, [97, 96, 31], ⟨78, true, (162613/500000)⟩⟩, ⟨.polynomial 67, [97, 45, 31], ⟨89, true, (341311/1000000)⟩⟩, ⟨.polynomial 68, [28, 93, 87], ⟨123, true, (7629/25000)⟩⟩, ⟨.polynomial 69, [29, 93, 46], ⟨239, true, (79579/250000)⟩⟩, ⟨.polynomial 70, [32, 46, 87], ⟨245, true, (375739/1000000)⟩⟩]
def state33 : List Endpoint := [⟨245, true, (375739/1000000)⟩, ⟨239, true, (79579/250000)⟩, ⟨123, true, (7629/25000)⟩, ⟨89, true, (341311/1000000)⟩, ⟨78, true, (162613/500000)⟩, ⟨49, true, (420771/1000000)⟩, ⟨48, true, (36713/100000)⟩, ⟨14, true, (423281/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 71, [97, 95, 29], ⟨259, true, (392979/1000000)⟩⟩, ⟨.polynomial 72, [89, 85, 31], ⟨456, true, (146821/500000)⟩⟩, ⟨.polynomial 73, [87, 86, 18], ⟨146, true, (176903/500000)⟩⟩, ⟨.polynomial 74, [87, 85, 18], ⟨469, true, (377589/1000000)⟩⟩, ⟨.polynomial 1, [6, 55, 104, 103, 69], ⟨234, true, (24877/200000)⟩⟩, ⟨.polynomial 5, [7, 98, 105, 99, 75], ⟨138, true, (104637/1000000)⟩⟩, ⟨.polynomial 91, [106, 49, 7, 99, 76], ⟨389, true, (4771/50000)⟩⟩, ⟨.polynomial 6, [19, 92, 111, 106, 80], ⟨247, true, (5003/40000)⟩⟩]
def state34 : List Endpoint := [⟨247, true, (5003/40000)⟩, ⟨389, true, (4771/50000)⟩, ⟨138, true, (104637/1000000)⟩, ⟨234, true, (24877/200000)⟩, ⟨469, true, (377589/1000000)⟩, ⟨146, true, (176903/500000)⟩, ⟨456, true, (146821/500000)⟩, ⟨259, true, (392979/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 76, [18, 93, 112, 102, 81], ⟨347, true, (24699/250000)⟩⟩, ⟨.polynomial 7, [4, 51, 107, 102, 72], ⟨248, true, (130869/1000000)⟩⟩, ⟨.polynomial 14, [118, 60, 113, 109, 83], ⟨129, true, (97813/1000000)⟩⟩, ⟨.polynomial 15, [20, 92, 114, 103, 83], ⟨139, true, (105669/1000000)⟩⟩, ⟨.polynomial 16, [110, 93, 1, 98, 56], ⟨149, true, (12277/125000)⟩⟩, ⟨.polynomial 77, [103, 19, 35, 20, 7, 118, 90], ⟨168, true, (20101/200000)⟩⟩, ⟨.polynomial 17, [1, 121, 3, 119, 112, 41, 81], ⟨69, true, (120949/1000000)⟩⟩, ⟨.polynomial 78, [61, 110, 13, 55, 120, 14, 81], ⟨56, true, (115489/1000000)⟩⟩]
def state35 : List Endpoint := [⟨56, true, (115489/1000000)⟩, ⟨69, true, (120949/1000000)⟩, ⟨168, true, (20101/200000)⟩, ⟨149, true, (12277/125000)⟩, ⟨139, true, (105669/1000000)⟩, ⟨129, true, (97813/1000000)⟩, ⟨248, true, (130869/1000000)⟩, ⟨347, true, (24699/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 21, [105, 111, 13, 15, 14, 5, 82], ⟨156, true, (204503/1000000)⟩⟩, ⟨.polynomial 79, [4, 48, 6, 56, 115, 107, 84], ⟨369, true, (21337/200000)⟩⟩, ⟨.polynomial 80, [104, 31, 17, 9, 116, 109, 86], ⟨379, true, (16987/100000)⟩⟩, ⟨.polynomial 27, [14, 2, 113, 116, 21, 17, 86], ⟨356, true, (177667/1000000)⟩⟩, ⟨.polynomial 81, [26, 48, 23, 108, 25, 100, 81], ⟨57, true, (166811/1000000)⟩⟩, ⟨.polynomial 82, [120, 49, 8, 68, 10, 109, 87], ⟨157, true, (62939/500000)⟩⟩, ⟨.polynomial 29, [12, 50, 77, 110, 120, 102, 83], ⟨257, true, (79223/500000)⟩⟩, ⟨.polynomial 83, [35, 104, 30, 22, 82, 83, 90], ⟨59, true, (19107/125000)⟩⟩]
def state36 : List Endpoint := [⟨59, true, (19107/125000)⟩, ⟨257, true, (79223/500000)⟩, ⟨157, true, (62939/500000)⟩, ⟨57, true, (166811/1000000)⟩, ⟨356, true, (177667/1000000)⟩, ⟨379, true, (16987/100000)⟩, ⟨369, true, (21337/200000)⟩, ⟨156, true, (204503/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨59, true, (19107/125000)⟩, ⟨257, true, (79223/500000)⟩, ⟨157, true, (62939/500000)⟩, ⟨57, true, (166811/1000000)⟩, ⟨356, true, (177667/1000000)⟩, ⟨379, true, (16987/100000)⟩, ⟨369, true, (21337/200000)⟩, ⟨56, true, (115489/1000000)⟩, ⟨69, true, (120949/1000000)⟩, ⟨168, true, (20101/200000)⟩, ⟨149, true, (12277/125000)⟩, ⟨139, true, (105669/1000000)⟩, ⟨129, true, (97813/1000000)⟩, ⟨248, true, (130869/1000000)⟩, ⟨347, true, (24699/250000)⟩, ⟨247, true, (5003/40000)⟩, ⟨389, true, (4771/50000)⟩, ⟨138, true, (104637/1000000)⟩, ⟨234, true, (24877/200000)⟩, ⟨469, true, (377589/1000000)⟩, ⟨146, true, (176903/500000)⟩, ⟨259, true, (392979/1000000)⟩, ⟨245, true, (375739/1000000)⟩, ⟨123, true, (7629/25000)⟩, ⟨78, true, (162613/500000)⟩, ⟨48, true, (36713/100000)⟩, ⟨14, true, (423281/1000000)⟩, ⟨37, true, (79381/250000)⟩, ⟨34, true, (29/80)⟩, ⟨27, true, (57977/200000)⟩, ⟨24, true, (31869/100000)⟩, ⟨237, true, (148859/1000000)⟩, ⟨378, true, (4751/50000)⟩, ⟨167, true, (83903/500000)⟩, ⟨279, true, (202793/500000)⟩, ⟨127, true, (194277/500000)⟩, ⟨179, true, (19179/200000)⟩, ⟨267, true, (20777/200000)⟩, ⟨246, true, (13269/100000)⟩, ⟨17, true, (237281/1000000)⟩, ⟨16, true, (25297/200000)⟩, ⟨236, true, (2979/25000)⟩, ⟨279, false, (126863/200000)⟩, ⟨169, true, (47541/500000)⟩, ⟨689, true, (128033/1000000)⟩, ⟨278, true, (148977/1000000)⟩, ⟨289, true, (159641/500000)⟩, ⟨128, true, (289059/1000000)⟩, ⟨127, false, (1297/2000)⟩, ⟨27, false, (550313/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 28, 30, 31, 32, 34, 35, 36, 37, 38, 40, 41, 42, 44, 45, 49, 50, 51, 55, 56, 58, 59, 65, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 84, [22, 43, 77, 87, 21, 20, 57], ⟨156, true, (209257/1000000)⟩⟩, ⟨.polynomial 32, [78, 46, 22, 75, 90, 72, 60], ⟨789, true, (33317/200000)⟩⟩, ⟨.polynomial 85, [32, 38, 28, 36, 101, 75, 60], ⟨79, true, (120301/500000)⟩⟩, ⟨.polynomial 36, [98, 6, 82], ⟨45, true, (352811/1000000)⟩⟩, ⟨.polynomial 38, [99, 1, 77], ⟨49, true, (213301/500000)⟩⟩, ⟨.polynomial 39, [97, 13, 49], ⟨89, true, (170991/500000)⟩⟩, ⟨.polynomial 40, [47, 92, 12], ⟨239, true, (63769/200000)⟩⟩, ⟨.polynomial 41, [22, 8, 86], ⟨245, true, (376521/1000000)⟩⟩]
def state37 : List Endpoint := [⟨245, true, (376521/1000000)⟩, ⟨239, true, (63769/200000)⟩, ⟨89, true, (170991/500000)⟩, ⟨49, true, (213301/500000)⟩, ⟨45, true, (352811/1000000)⟩, ⟨79, true, (120301/500000)⟩, ⟨789, true, (33317/200000)⟩, ⟨156, true, (209257/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 86, [0, 65, 59], ⟨259, false, (374487/500000)⟩⟩, ⟨.polynomial 42, [97, 96, 8], ⟨125, true, (395257/1000000)⟩⟩, ⟨.polynomial 87, [24, 92, 89], ⟨345, true, (71199/250000)⟩⟩, ⟨.polynomial 88, [25, 16, 84], ⟨349, true, (180833/500000)⟩⟩, ⟨.polynomial 48, [86, 85, 10], ⟨489, true, (70517/200000)⟩⟩, ⟨.polynomial 89, [37, 62], ⟨278, true, (150273/1000000)⟩⟩, ⟨.polynomial 90, [43, 56], ⟨29, true, (5507/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [84, 103, 22, 113, 43, 33, 4], ⟨346, true, (178099/1000000)⟩⟩]
def state38 : List Endpoint := [⟨346, true, (178099/1000000)⟩, ⟨29, true, (5507/50000)⟩, ⟨278, true, (150273/1000000)⟩, ⟨489, true, (70517/200000)⟩, ⟨349, true, (180833/500000)⟩, ⟨345, true, (71199/250000)⟩, ⟨125, true, (395257/1000000)⟩, ⟨259, false, (374487/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [85, 104, 23, 114, 43, 47, 98], ⟨367, true, (132611/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,8, true⟩, [86, 105, 24, 115, 42, 30, 95], ⟨468, true, (91339/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 7,8, true⟩, [85, 22, 25, 115, 42, 50, 89], ⟨678, true, (70169/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [85, 100, 59, 116, 13, 35, 89], ⟨689, true, (32137/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [85, 3, 113, 117, 114, 31, 56], ⟨169, true, (95107/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [85, 97, 60, 116, 6, 78, 33], ⟨279, false, (634303/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [84, 31, 114, 62, 122, 45, 113], ⟨236, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [83, 104, 110, 0, 24, 105, 25], ⟨567, true, (338/3125)⟩⟩]
def state39 : List Endpoint := [⟨567, true, (338/3125)⟩, ⟨236, true, (119203/1000000)⟩, ⟨279, false, (634303/1000000)⟩, ⟨169, true, (95107/1000000)⟩, ⟨689, true, (32137/250000)⟩, ⟨678, true, (70169/500000)⟩, ⟨468, true, (91339/500000)⟩, ⟨367, true, (132611/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [82, 44, 111, 62, 45, 101, 96], ⟨569, true, (214089/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [83, 101, 60, 40, 46, 102, 97], ⟨579, true, (124829/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [83, 45, 112, 64, 125, 52, 120], ⟨16, true, (32011/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [84, 100, 61, 42, 126, 53, 121], ⟨17, true, (245833/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [19, 3, 114, 116, 20, 117], ⟨246, true, (66463/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [20, 4, 115, 117, 87, 109, 39], ⟨146, false, (126259/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,9, true⟩, [21, 5, 116, 118, 87, 107], ⟨469, false, (323639/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [79, 64, 68, 118, 122, 48, 63], ⟨368, true, (95153/1000000)⟩⟩]
def state40 : List Endpoint := [⟨368, true, (95153/1000000)⟩, ⟨469, false, (323639/500000)⟩, ⟨146, false, (126259/200000)⟩, ⟨246, true, (66463/500000)⟩, ⟨17, true, (245833/1000000)⟩, ⟨16, true, (32011/250000)⟩, ⟨579, true, (124829/1000000)⟩, ⟨569, true, (214089/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨368, true, (95153/1000000)⟩, ⟨469, false, (323639/500000)⟩, ⟨146, false, (126259/200000)⟩, ⟨246, true, (66463/500000)⟩, ⟨17, true, (245833/1000000)⟩, ⟨16, true, (32011/250000)⟩, ⟨579, true, (124829/1000000)⟩, ⟨569, true, (214089/1000000)⟩, ⟨567, true, (338/3125)⟩, ⟨236, true, (119203/1000000)⟩, ⟨279, false, (634303/1000000)⟩, ⟨169, true, (95107/1000000)⟩, ⟨689, true, (32137/250000)⟩, ⟨678, true, (70169/500000)⟩, ⟨468, true, (91339/500000)⟩, ⟨367, true, (132611/1000000)⟩, ⟨346, true, (178099/1000000)⟩, ⟨29, true, (5507/50000)⟩, ⟨278, true, (150273/1000000)⟩, ⟨489, true, (70517/200000)⟩, ⟨349, true, (180833/500000)⟩, ⟨125, true, (395257/1000000)⟩, ⟨259, false, (374487/500000)⟩, ⟨245, true, (376521/1000000)⟩, ⟨239, true, (63769/200000)⟩, ⟨89, true, (170991/500000)⟩, ⟨49, true, (213301/500000)⟩, ⟨45, true, (352811/1000000)⟩, ⟨156, true, (209257/1000000)⟩, ⟨59, true, (19107/125000)⟩, ⟨257, true, (79223/500000)⟩, ⟨369, true, (21337/200000)⟩, ⟨69, true, (120949/1000000)⟩, ⟨168, true, (20101/200000)⟩, ⟨149, true, (12277/125000)⟩, ⟨139, true, (105669/1000000)⟩, ⟨248, true, (130869/1000000)⟩, ⟨347, true, (24699/250000)⟩, ⟨138, true, (104637/1000000)⟩, ⟨234, true, (24877/200000)⟩, ⟨469, true, (377589/1000000)⟩, ⟨146, true, (176903/500000)⟩, ⟨259, true, (392979/1000000)⟩, ⟨289, true, (159641/500000)⟩, ⟨128, true, (289059/1000000)⟩, ⟨127, false, (1297/2000)⟩, ⟨27, false, (550313/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 31, 32, 33, 38, 40, 41, 42, 43, 45, 46, 49, 50, 51, 52, 53, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [52, 75, 78, 37, 9, 3, 84], ⟨267, true, (103931/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [53, 76, 79, 38, 36, 35, 69], ⟨179, true, (23989/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [52, 69, 72, 77, 28, 31, 27], ⟨79, true, (48881/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,1, true⟩, [53, 70, 73, 78, 89, 24, 47], ⟨127, true, (78031/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [54, 71, 74, 79, 89, 46, 47], ⟨279, true, (101993/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [55, 72, 75, 80, 46, 33, 38], ⟨167, true, (86057/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [56, 73, 76, 81, 46, 13, 18], ⟨679, true, (194723/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [9, 1, 78, 79, 87, 45, 7], ⟨378, true, (95031/1000000)⟩⟩]
def state41 : List Endpoint := [⟨378, true, (95031/1000000)⟩, ⟨679, true, (194723/1000000)⟩, ⟨167, true, (86057/500000)⟩, ⟨279, true, (101993/250000)⟩, ⟨127, true, (78031/200000)⟩, ⟨79, true, (48881/200000)⟩, ⟨179, true, (23989/250000)⟩, ⟨267, true, (103931/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [9, 1, 77, 79, 47, 17, 32], ⟨237, true, (74723/500000)⟩⟩, ⟨.polynomial 57, [103, 101, 12], ⟨24, true, (159463/500000)⟩⟩, ⟨.polynomial 58, [104, 99, 9], ⟨27, true, (289931/1000000)⟩⟩, ⟨.polynomial 59, [104, 103, 27], ⟨34, true, (364099/1000000)⟩⟩, ⟨.polynomial 60, [105, 17, 89], ⟨13, true, (78511/250000)⟩⟩, ⟨.polynomial 61, [106, 102, 28], ⟨37, true, (318611/1000000)⟩⟩, ⟨.polynomial 63, [105, 18, 86], ⟨14, true, (431833/1000000)⟩⟩, ⟨.polynomial 64, [107, 103, 29], ⟨48, true, (184339/500000)⟩⟩]
def state42 : List Endpoint := [⟨48, true, (184339/500000)⟩, ⟨14, true, (431833/1000000)⟩, ⟨37, true, (318611/1000000)⟩, ⟨13, true, (78511/250000)⟩, ⟨34, true, (364099/1000000)⟩, ⟨27, true, (289931/1000000)⟩, ⟨24, true, (159463/500000)⟩, ⟨237, true, (74723/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 65, [107, 13, 85], ⟨49, true, (86081/200000)⟩⟩, ⟨.polynomial 66, [106, 105, 30], ⟨78, true, (163169/500000)⟩⟩, ⟨.polynomial 67, [106, 50, 30], ⟨89, true, (342497/1000000)⟩⟩, ⟨.polynomial 68, [28, 102, 96], ⟨123, true, (305203/1000000)⟩⟩, ⟨.polynomial 69, [29, 102, 51], ⟨239, true, (39861/125000)⟩⟩, ⟨.polynomial 71, [105, 103, 28], ⟨259, true, (400089/1000000)⟩⟩, ⟨.polynomial 72, [97, 93, 30], ⟨456, true, (3677/12500)⟩⟩, ⟨.polynomial 73, [95, 94, 17], ⟨146, true, (179057/500000)⟩⟩]
def state43 : List Endpoint := [⟨146, true, (179057/500000)⟩, ⟨456, true, (3677/12500)⟩, ⟨259, true, (400089/1000000)⟩, ⟨239, true, (39861/125000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨89, true, (342497/1000000)⟩, ⟨78, true, (163169/500000)⟩, ⟨49, true, (86081/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 74, [95, 93, 17], ⟨469, true, (380723/1000000)⟩⟩, ⟨.polynomial 1, [5, 61, 112, 111, 78], ⟨234, true, (62429/500000)⟩⟩, ⟨.polynomial 5, [6, 106, 113, 107, 83], ⟨138, true, (104643/1000000)⟩⟩, ⟨.polynomial 91, [114, 47, 6, 107, 84], ⟨389, true, (95897/1000000)⟩⟩, ⟨.polynomial 6, [18, 100, 119, 114, 88], ⟨247, true, (7819/62500)⟩⟩, ⟨.polynomial 76, [17, 101, 120, 110, 89], ⟨347, true, (98993/1000000)⟩⟩, ⟨.polynomial 7, [4, 49, 115, 110, 81], ⟨248, true, (65691/500000)⟩⟩, ⟨.polynomial 14, [126, 65, 121, 117, 91], ⟨129, true, (24461/250000)⟩⟩]
def state44 : List Endpoint := [⟨129, true, (24461/250000)⟩, ⟨248, true, (65691/500000)⟩, ⟨347, true, (98993/1000000)⟩, ⟨247, true, (7819/62500)⟩, ⟨389, true, (95897/1000000)⟩, ⟨138, true, (104643/1000000)⟩, ⟨234, true, (62429/500000)⟩, ⟨469, true, (380723/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 15, [19, 100, 122, 111, 91], ⟨139, true, (105889/1000000)⟩⟩, ⟨.polynomial 16, [118, 101, 1, 106, 55], ⟨149, true, (98323/1000000)⟩⟩, ⟨.polynomial 77, [111, 18, 34, 19, 7, 126, 98], ⟨168, true, (101661/1000000)⟩⟩, ⟨.polynomial 17, [1, 129, 3, 127, 120, 40, 90], ⟨69, true, (61099/500000)⟩⟩, ⟨.polynomial 78, [63, 118, 13, 53, 128, 14, 90], ⟨56, true, (2337/20000)⟩⟩, ⟨.polynomial 21, [113, 119, 13, 15, 14, 5, 91], ⟨156, true, (3272/15625)⟩⟩, ⟨.polynomial 79, [4, 47, 6, 54, 123, 115, 93], ⟨369, true, (106889/1000000)⟩⟩, ⟨.polynomial 80, [112, 30, 17, 9, 124, 117, 95], ⟨379, true, (171081/1000000)⟩⟩]
def state45 : List Endpoint := [⟨379, true, (171081/1000000)⟩, ⟨369, true, (106889/1000000)⟩, ⟨156, true, (3272/15625)⟩, ⟨56, true, (2337/20000)⟩, ⟨69, true, (61099/500000)⟩, ⟨168, true, (101661/1000000)⟩, ⟨149, true, (98323/1000000)⟩, ⟨139, true, (105889/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨379, true, (171081/1000000)⟩, ⟨369, true, (106889/1000000)⟩, ⟨156, true, (3272/15625)⟩, ⟨56, true, (2337/20000)⟩, ⟨69, true, (61099/500000)⟩, ⟨168, true, (101661/1000000)⟩, ⟨149, true, (98323/1000000)⟩, ⟨139, true, (105889/1000000)⟩, ⟨129, true, (24461/250000)⟩, ⟨248, true, (65691/500000)⟩, ⟨347, true, (98993/1000000)⟩, ⟨247, true, (7819/62500)⟩, ⟨389, true, (95897/1000000)⟩, ⟨138, true, (104643/1000000)⟩, ⟨234, true, (62429/500000)⟩, ⟨469, true, (380723/1000000)⟩, ⟨146, true, (179057/500000)⟩, ⟨456, true, (3677/12500)⟩, ⟨259, true, (400089/1000000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨89, true, (342497/1000000)⟩, ⟨78, true, (163169/500000)⟩, ⟨49, true, (86081/200000)⟩, ⟨48, true, (184339/500000)⟩, ⟨14, true, (431833/1000000)⟩, ⟨37, true, (318611/1000000)⟩, ⟨34, true, (364099/1000000)⟩, ⟨27, true, (289931/1000000)⟩, ⟨24, true, (159463/500000)⟩, ⟨237, true, (74723/500000)⟩, ⟨378, true, (95031/1000000)⟩, ⟨167, true, (86057/500000)⟩, ⟨279, true, (101993/250000)⟩, ⟨127, true, (78031/200000)⟩, ⟨179, true, (23989/250000)⟩, ⟨267, true, (103931/1000000)⟩, ⟨246, true, (66463/500000)⟩, ⟨17, true, (245833/1000000)⟩, ⟨16, true, (32011/250000)⟩, ⟨579, true, (124829/1000000)⟩, ⟨236, true, (119203/1000000)⟩, ⟨279, false, (634303/1000000)⟩, ⟨169, true, (95107/1000000)⟩, ⟨689, true, (32137/250000)⟩, ⟨278, true, (150273/1000000)⟩, ⟨245, true, (376521/1000000)⟩, ⟨257, true, (79223/500000)⟩, ⟨289, true, (159641/500000)⟩, ⟨128, true, (289059/1000000)⟩, ⟨127, false, (1297/2000)⟩, ⟨27, false, (550313/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 34, 35, 36, 38, 39, 43, 44, 45, 46, 49, 50, 51, 52, 58, 63, 70, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 27, [14, 2, 85, 88, 19, 17, 59], ⟨356, true, (178671/1000000)⟩⟩, ⟨.polynomial 81, [24, 40, 21, 80, 23, 72, 54], ⟨57, true, (169207/1000000)⟩⟩, ⟨.polynomial 82, [92, 41, 8, 48, 10, 81, 60], ⟨157, true, (63497/500000)⟩⟩, ⟨.polynomial 29, [12, 42, 50, 82, 92, 74, 56], ⟨257, true, (158779/1000000)⟩⟩, ⟨.polynomial 83, [32, 76, 28, 22, 55, 56, 63], ⟨59, true, (80109/500000)⟩⟩, ⟨.polynomial 84, [50, 47, 82, 92, 23, 21, 63], ⟨156, true, (214189/1000000)⟩⟩, ⟨.polynomial 32, [83, 50, 24, 80, 95, 77, 66], ⟨789, true, (83859/500000)⟩⟩, ⟨.polynomial 85, [35, 41, 31, 39, 106, 80, 66], ⟨79, true, (245783/1000000)⟩⟩]
def state46 : List Endpoint := [⟨79, true, (245783/1000000)⟩, ⟨789, true, (83859/500000)⟩, ⟨156, true, (214189/1000000)⟩, ⟨59, true, (80109/500000)⟩, ⟨257, true, (158779/1000000)⟩, ⟨157, true, (63497/500000)⟩, ⟨57, true, (169207/1000000)⟩, ⟨356, true, (178671/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 36, [103, 6, 87], ⟨45, true, (355207/1000000)⟩⟩, ⟨.polynomial 38, [104, 1, 82], ⟨49, true, (431783/1000000)⟩⟩, ⟨.polynomial 39, [102, 14, 53], ⟨89, true, (171873/500000)⟩⟩, ⟨.polynomial 40, [51, 97, 12], ⟨239, true, (79773/250000)⟩⟩, ⟨.polynomial 41, [23, 8, 91], ⟨245, true, (376883/1000000)⟩⟩, ⟨.polynomial 86, [0, 71, 65], ⟨259, false, (187153/250000)⟩⟩, ⟨.polynomial 42, [102, 101, 8], ⟨125, true, (400189/1000000)⟩⟩, ⟨.polynomial 87, [25, 97, 94], ⟨345, true, (284993/1000000)⟩⟩]
def state47 : List Endpoint := [⟨345, true, (284993/1000000)⟩, ⟨125, true, (400189/1000000)⟩, ⟨259, false, (187153/250000)⟩, ⟨245, true, (376883/1000000)⟩, ⟨239, true, (79773/250000)⟩, ⟨89, true, (171873/500000)⟩, ⟨49, true, (431783/1000000)⟩, ⟨45, true, (355207/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 88, [26, 16, 89], ⟨349, true, (181537/500000)⟩⟩, ⟨.polynomial 48, [91, 90, 10], ⟨489, true, (176859/500000)⟩⟩, ⟨.polynomial 89, [39, 68], ⟨278, true, (150787/1000000)⟩⟩, ⟨.polynomial 90, [46, 60], ⟨29, true, (110161/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [89, 108, 23, 118, 46, 34, 4], ⟨346, true, (89343/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [90, 109, 24, 119, 46, 50, 103], ⟨367, true, (132967/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,8, true⟩, [91, 110, 25, 120, 45, 31, 100], ⟨468, true, (183261/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 7,8, true⟩, [90, 22, 26, 120, 44, 53, 94], ⟨678, true, (35209/250000)⟩⟩]
def state48 : List Endpoint := [⟨678, true, (35209/250000)⟩, ⟨468, true, (183261/1000000)⟩, ⟨367, true, (132967/1000000)⟩, ⟨346, true, (89343/500000)⟩, ⟨29, true, (110161/1000000)⟩, ⟨278, true, (150787/1000000)⟩, ⟨489, true, (176859/500000)⟩, ⟨349, true, (181537/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [90, 105, 62, 121, 22, 106, 21], ⟨567, true, (6783/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [91, 106, 63, 122, 14, 37, 95], ⟨689, true, (64447/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [91, 4, 119, 123, 120, 33, 60], ⟨169, true, (19029/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [91, 103, 64, 122, 7, 85, 35], ⟨279, false, (79287/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [90, 33, 120, 66, 128, 47, 119], ⟨236, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [88, 45, 116, 65, 47, 106, 101], ⟨569, true, (218469/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [89, 106, 63, 41, 48, 107, 102], ⟨579, true, (125583/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [89, 46, 117, 67, 130, 55, 125], ⟨16, true, (128951/1000000)⟩⟩]
def state49 : List Endpoint := [⟨16, true, (128951/1000000)⟩, ⟨579, true, (125583/1000000)⟩, ⟨569, true, (218469/1000000)⟩, ⟨236, true, (14901/125000)⟩, ⟨279, false, (79287/125000)⟩, ⟨169, true, (19029/200000)⟩, ⟨689, true, (64447/500000)⟩, ⟨567, true, (6783/62500)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨16, true, (128951/1000000)⟩, ⟨579, true, (125583/1000000)⟩, ⟨569, true, (218469/1000000)⟩, ⟨236, true, (14901/125000)⟩, ⟨279, false, (79287/125000)⟩, ⟨169, true, (19029/200000)⟩, ⟨689, true, (64447/500000)⟩, ⟨567, true, (6783/62500)⟩, ⟨678, true, (35209/250000)⟩, ⟨468, true, (183261/1000000)⟩, ⟨367, true, (132967/1000000)⟩, ⟨346, true, (89343/500000)⟩, ⟨29, true, (110161/1000000)⟩, ⟨278, true, (150787/1000000)⟩, ⟨489, true, (176859/500000)⟩, ⟨349, true, (181537/500000)⟩, ⟨125, true, (400189/1000000)⟩, ⟨259, false, (187153/250000)⟩, ⟨245, true, (376883/1000000)⟩, ⟨239, true, (79773/250000)⟩, ⟨89, true, (171873/500000)⟩, ⟨49, true, (431783/1000000)⟩, ⟨45, true, (355207/1000000)⟩, ⟨156, true, (214189/1000000)⟩, ⟨59, true, (80109/500000)⟩, ⟨257, true, (158779/1000000)⟩, ⟨369, true, (106889/1000000)⟩, ⟨69, true, (61099/500000)⟩, ⟨168, true, (101661/1000000)⟩, ⟨149, true, (98323/1000000)⟩, ⟨139, true, (105889/1000000)⟩, ⟨248, true, (65691/500000)⟩, ⟨347, true, (98993/1000000)⟩, ⟨247, true, (7819/62500)⟩, ⟨138, true, (104643/1000000)⟩, ⟨234, true, (62429/500000)⟩, ⟨469, true, (380723/1000000)⟩, ⟨146, true, (179057/500000)⟩, ⟨14, true, (431833/1000000)⟩, ⟨378, true, (95031/1000000)⟩, ⟨167, true, (86057/500000)⟩, ⟨279, true, (101993/250000)⟩, ⟨267, true, (103931/1000000)⟩, ⟨289, true, (159641/500000)⟩, ⟨128, true, (289059/1000000)⟩, ⟨127, false, (1297/2000)⟩, ⟨27, false, (550313/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 33, 36, 37, 38, 39, 41, 42, 43, 45, 46, 47, 48, 56, 62, 63, 64, 67, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [54, 69, 41, 33, 95, 38, 90], ⟨17, true, (31339/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [18, 3, 83, 85, 19, 86], ⟨246, true, (26607/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [19, 4, 84, 86, 57, 78, 31], ⟨146, false, (631163/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,9, true⟩, [20, 5, 85, 87, 57, 76], ⟨469, false, (10112/15625)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [49, 44, 46, 87, 91, 38, 43], ⟨368, true, (95157/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [57, 80, 83, 37, 8, 3, 89], ⟨267, true, (2079/20000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [58, 81, 84, 38, 36, 35, 74], ⟨179, true, (9601/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [57, 74, 77, 82, 28, 31, 27], ⟨79, true, (250229/1000000)⟩⟩]
def state50 : List Endpoint := [⟨79, true, (250229/1000000)⟩, ⟨179, true, (9601/100000)⟩, ⟨267, true, (2079/20000)⟩, ⟨368, true, (95157/1000000)⟩, ⟨469, false, (10112/15625)⟩, ⟨146, false, (631163/1000000)⟩, ⟨246, true, (26607/200000)⟩, ⟨17, true, (31339/125000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 2,1, true⟩, [58, 75, 78, 83, 94, 24, 52], ⟨127, true, (39113/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [59, 76, 79, 84, 46, 32, 37], ⟨167, true, (2183/12500)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [60, 77, 80, 85, 46, 12, 16], ⟨679, true, (98209/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [8, 1, 82, 83, 91, 45, 6], ⟨378, true, (95033/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [8, 1, 81, 83, 47, 15, 31], ⟨237, true, (74823/500000)⟩⟩, ⟨.polynomial 57, [107, 105, 11], ⟨24, true, (63807/200000)⟩⟩, ⟨.polynomial 58, [108, 103, 8], ⟨27, true, (5799/20000)⟩⟩, ⟨.polynomial 59, [108, 107, 26], ⟨34, true, (182343/500000)⟩⟩]
def state51 : List Endpoint := [⟨34, true, (182343/500000)⟩, ⟨27, true, (5799/20000)⟩, ⟨24, true, (63807/200000)⟩, ⟨237, true, (74823/500000)⟩, ⟨378, true, (95033/1000000)⟩, ⟨679, true, (98209/500000)⟩, ⟨167, true, (2183/12500)⟩, ⟨127, true, (39113/100000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 60, [109, 16, 93], ⟨13, true, (314951/1000000)⟩⟩, ⟨.polynomial 61, [110, 106, 27], ⟨37, true, (318967/1000000)⟩⟩, ⟨.polynomial 63, [109, 17, 90], ⟨14, true, (54589/125000)⟩⟩, ⟨.polynomial 64, [111, 107, 28], ⟨48, true, (369261/1000000)⟩⟩, ⟨.polynomial 65, [111, 12, 89], ⟨49, true, (436229/1000000)⟩⟩, ⟨.polynomial 66, [110, 109, 29], ⟨78, true, (81709/250000)⟩⟩, ⟨.polynomial 67, [110, 49, 28], ⟨89, true, (86023/250000)⟩⟩, ⟨.polynomial 68, [26, 106, 100], ⟨123, true, (38151/125000)⟩⟩]
def state52 : List Endpoint := [⟨123, true, (38151/125000)⟩, ⟨89, true, (86023/250000)⟩, ⟨78, true, (81709/250000)⟩, ⟨49, true, (436229/1000000)⟩, ⟨48, true, (369261/1000000)⟩, ⟨14, true, (54589/125000)⟩, ⟨37, true, (318967/1000000)⟩, ⟨13, true, (314951/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 69, [27, 106, 50], ⟨239, true, (319097/1000000)⟩⟩, ⟨.polynomial 71, [109, 107, 27], ⟨259, true, (404469/1000000)⟩⟩, ⟨.polynomial 72, [101, 97, 33], ⟨456, true, (4602/15625)⟩⟩, ⟨.polynomial 73, [99, 98, 17], ⟨146, true, (1127/3125)⟩⟩, ⟨.polynomial 74, [99, 97, 17], ⟨469, true, (191209/500000)⟩⟩, ⟨.polynomial 1, [5, 60, 116, 115, 82], ⟨234, true, (62523/500000)⟩⟩, ⟨.polynomial 5, [6, 110, 117, 111, 87], ⟨138, true, (26161/250000)⟩⟩, ⟨.polynomial 91, [118, 46, 6, 111, 88], ⟨389, true, (769/8000)⟩⟩]
def state53 : List Endpoint := [⟨389, true, (769/8000)⟩, ⟨138, true, (26161/250000)⟩, ⟨234, true, (62523/500000)⟩, ⟨469, true, (191209/500000)⟩, ⟨146, true, (1127/3125)⟩, ⟨456, true, (4602/15625)⟩, ⟨259, true, (404469/1000000)⟩, ⟨239, true, (319097/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨389, true, (769/8000)⟩, ⟨138, true, (26161/250000)⟩, ⟨234, true, (62523/500000)⟩, ⟨469, true, (191209/500000)⟩, ⟨146, true, (1127/3125)⟩, ⟨456, true, (4602/15625)⟩, ⟨259, true, (404469/1000000)⟩, ⟨123, true, (38151/125000)⟩, ⟨89, true, (86023/250000)⟩, ⟨78, true, (81709/250000)⟩, ⟨49, true, (436229/1000000)⟩, ⟨48, true, (369261/1000000)⟩, ⟨14, true, (54589/125000)⟩, ⟨37, true, (318967/1000000)⟩, ⟨13, true, (314951/1000000)⟩, ⟨34, true, (182343/500000)⟩, ⟨27, true, (5799/20000)⟩, ⟨24, true, (63807/200000)⟩, ⟨237, true, (74823/500000)⟩, ⟨378, true, (95033/1000000)⟩, ⟨127, true, (39113/100000)⟩, ⟨179, true, (9601/100000)⟩, ⟨368, true, (95157/1000000)⟩, ⟨246, true, (26607/200000)⟩, ⟨17, true, (31339/125000)⟩, ⟨16, true, (128951/1000000)⟩, ⟨579, true, (125583/1000000)⟩, ⟨236, true, (14901/125000)⟩, ⟨279, false, (79287/125000)⟩, ⟨169, true, (19029/200000)⟩, ⟨689, true, (64447/500000)⟩, ⟨346, true, (89343/500000)⟩, ⟨29, true, (110161/1000000)⟩, ⟨278, true, (150787/1000000)⟩, ⟨489, true, (176859/500000)⟩, ⟨259, false, (187153/250000)⟩, ⟨245, true, (376883/1000000)⟩, ⟨45, true, (355207/1000000)⟩, ⟨156, true, (214189/1000000)⟩, ⟨257, true, (158779/1000000)⟩, ⟨149, true, (98323/1000000)⟩, ⟨289, true, (159641/500000)⟩, ⟨128, true, (289059/1000000)⟩, ⟨127, false, (1297/2000)⟩, ⟨27, false, (550313/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 25, 27, 30, 31, 32, 33, 35, 36, 37, 38, 43, 44, 45, 46, 49, 50, 54, 55, 57, 61, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 6, [17, 70, 89, 84, 58], ⟨247, true, (125117/1000000)⟩⟩, ⟨.polynomial 76, [16, 71, 90, 80, 59], ⟨347, true, (49533/500000)⟩⟩, ⟨.polynomial 7, [4, 36, 85, 80, 51], ⟨248, true, (131633/1000000)⟩⟩, ⟨.polynomial 14, [96, 43, 91, 87, 61], ⟨129, true, (48929/500000)⟩⟩, ⟨.polynomial 15, [18, 70, 92, 81, 61], ⟨139, true, (106017/1000000)⟩⟩, ⟨.polynomial 16, [88, 71, 1, 76, 40], ⟨149, true, (24593/250000)⟩⟩, ⟨.polynomial 77, [81, 17, 28, 18, 7, 96, 68], ⟨168, true, (102283/1000000)⟩⟩, ⟨.polynomial 92, [43, 95, 13, 19, 53, 52, 59], ⟨15, true, (170777/1000000)⟩⟩]
def state54 : List Endpoint := [⟨15, true, (170777/1000000)⟩, ⟨168, true, (102283/1000000)⟩, ⟨149, true, (24593/250000)⟩, ⟨139, true, (106017/1000000)⟩, ⟨129, true, (48929/500000)⟩, ⟨248, true, (131633/1000000)⟩, ⟨347, true, (49533/500000)⟩, ⟨247, true, (125117/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 17, [2, 100, 4, 98, 91, 33, 61], ⟨69, true, (122923/1000000)⟩⟩, ⟨.polynomial 78, [46, 89, 14, 41, 99, 15, 61], ⟨56, true, (58811/500000)⟩⟩, ⟨.polynomial 79, [4, 37, 6, 41, 93, 85, 63], ⟨369, true, (21393/200000)⟩⟩, ⟨.polynomial 80, [82, 29, 17, 9, 94, 87, 65], ⟨379, true, (8589/50000)⟩⟩, ⟨.polynomial 27, [14, 50, 91, 94, 19, 17, 65], ⟨356, true, (22441/125000)⟩⟩, ⟨.polynomial 81, [24, 39, 21, 86, 23, 78, 60], ⟨57, true, (170701/1000000)⟩⟩, ⟨.polynomial 82, [98, 40, 8, 53, 10, 87, 66], ⟨157, true, (63819/500000)⟩⟩, ⟨.polynomial 29, [12, 41, 56, 88, 98, 80, 62], ⟨257, true, (79483/500000)⟩⟩]
def state55 : List Endpoint := [⟨257, true, (79483/500000)⟩, ⟨157, true, (63819/500000)⟩, ⟨57, true, (170701/1000000)⟩, ⟨356, true, (22441/125000)⟩, ⟨379, true, (8589/50000)⟩, ⟨369, true, (21393/200000)⟩, ⟨56, true, (58811/500000)⟩, ⟨69, true, (122923/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 83, [33, 82, 28, 22, 61, 62, 69], ⟨59, true, (164639/1000000)⟩⟩, ⟨.polynomial 84, [53, 46, 88, 98, 23, 21, 69], ⟨156, true, (543/2500)⟩⟩, ⟨.polynomial 32, [89, 51, 24, 86, 101, 83, 72], ⟨789, true, (168377/1000000)⟩⟩, ⟨.polynomial 93, [64, 31, 72], ⟨24, false, (688783/1000000)⟩⟩, ⟨.polynomial 36, [109, 6, 93], ⟨45, true, (356701/1000000)⟩⟩, ⟨.polynomial 94, [46, 107, 14], ⟨18, true, (162117/500000)⟩⟩, ⟨.polynomial 39, [108, 13, 52], ⟨89, true, (344817/1000000)⟩⟩, ⟨.polynomial 40, [50, 103, 12], ⟨239, true, (319173/1000000)⟩⟩]
def state56 : List Endpoint := [⟨239, true, (319173/1000000)⟩, ⟨89, true, (344817/1000000)⟩, ⟨18, true, (162117/500000)⟩, ⟨45, true, (356701/1000000)⟩, ⟨24, false, (688783/1000000)⟩, ⟨789, true, (168377/1000000)⟩, ⟨156, true, (543/2500)⟩, ⟨59, true, (164639/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 41, [23, 8, 97], ⟨245, true, (377083/1000000)⟩⟩, ⟨.polynomial 86, [0, 77, 71], ⟨259, false, (187103/250000)⟩⟩, ⟨.polynomial 42, [108, 107, 8], ⟨125, true, (252/625)⟩⟩, ⟨.polynomial 87, [25, 103, 100], ⟨345, true, (142533/500000)⟩⟩, ⟨.polynomial 88, [26, 16, 95], ⟨349, true, (181923/500000)⟩⟩, ⟨.polynomial 48, [97, 96, 10], ⟨489, true, (354377/1000000)⟩⟩, ⟨.polynomial 89, [39, 74], ⟨278, true, (151017/1000000)⟩⟩, ⟨.polynomial 90, [47, 59], ⟨29, true, (11017/100000)⟩⟩]
def state57 : List Endpoint := [⟨29, true, (11017/100000)⟩, ⟨278, true, (151017/1000000)⟩, ⟨489, true, (354377/1000000)⟩, ⟨349, true, (181923/500000)⟩, ⟨345, true, (142533/500000)⟩, ⟨125, true, (252/625)⟩, ⟨259, false, (187103/250000)⟩, ⟨245, true, (377083/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [95, 114, 22, 124, 47, 34, 4], ⟨346, true, (178913/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [96, 115, 23, 125, 46, 51, 109], ⟨367, true, (16639/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,8, true⟩, [97, 116, 24, 126, 45, 31, 106], ⟨468, true, (183523/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 7,8, true⟩, [96, 22, 25, 126, 44, 54, 100], ⟨678, true, (8823/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [96, 111, 61, 127, 22, 112, 21], ⟨567, true, (108829/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [97, 112, 62, 128, 14, 37, 101], ⟨689, true, (64547/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [97, 4, 125, 129, 126, 33, 59], ⟨169, true, (9517/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [97, 109, 63, 128, 19, 84], ⟨27, false, (549397/1000000)⟩⟩]
def state58 : List Endpoint := [⟨27, false, (549397/1000000)⟩, ⟨169, true, (9517/100000)⟩, ⟨689, true, (64547/500000)⟩, ⟨567, true, (108829/1000000)⟩, ⟨678, true, (8823/62500)⟩, ⟨468, true, (183523/1000000)⟩, ⟨367, true, (16639/125000)⟩, ⟨346, true, (178913/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨27, false, (549397/1000000)⟩, ⟨169, true, (9517/100000)⟩, ⟨689, true, (64547/500000)⟩, ⟨567, true, (108829/1000000)⟩, ⟨678, true, (8823/62500)⟩, ⟨468, true, (183523/1000000)⟩, ⟨367, true, (16639/125000)⟩, ⟨346, true, (178913/1000000)⟩, ⟨29, true, (11017/100000)⟩, ⟨278, true, (151017/1000000)⟩, ⟨489, true, (354377/1000000)⟩, ⟨349, true, (181923/500000)⟩, ⟨125, true, (252/625)⟩, ⟨259, false, (187103/250000)⟩, ⟨245, true, (377083/1000000)⟩, ⟨239, true, (319173/1000000)⟩, ⟨89, true, (344817/1000000)⟩, ⟨18, true, (162117/500000)⟩, ⟨45, true, (356701/1000000)⟩, ⟨156, true, (543/2500)⟩, ⟨59, true, (164639/1000000)⟩, ⟨257, true, (79483/500000)⟩, ⟨369, true, (21393/200000)⟩, ⟨69, true, (122923/1000000)⟩, ⟨15, true, (170777/1000000)⟩, ⟨168, true, (102283/1000000)⟩, ⟨149, true, (24593/250000)⟩, ⟨139, true, (106017/1000000)⟩, ⟨129, true, (48929/500000)⟩, ⟨248, true, (131633/1000000)⟩, ⟨347, true, (49533/500000)⟩, ⟨247, true, (125117/1000000)⟩, ⟨138, true, (26161/250000)⟩, ⟨234, true, (62523/500000)⟩, ⟨469, true, (191209/500000)⟩, ⟨146, true, (1127/3125)⟩, ⟨259, true, (404469/1000000)⟩, ⟨123, true, (38151/125000)⟩, ⟨49, true, (436229/1000000)⟩, ⟨14, true, (54589/125000)⟩, ⟨378, true, (95033/1000000)⟩, ⟨127, true, (39113/100000)⟩, ⟨368, true, (95157/1000000)⟩, ⟨246, true, (26607/200000)⟩, ⟨17, true, (31339/125000)⟩, ⟨16, true, (128951/1000000)⟩, ⟨289, true, (159641/500000)⟩, ⟨128, true, (289059/1000000)⟩, ⟨127, false, (1297/2000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 44, 46, 47, 50, 52, 59, 60, 62, 63, 64, 65, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [62, 74, 44, 93, 8, 56, 28], ⟨279, false, (634293/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [61, 26, 91, 46, 99, 38, 90], ⟨236, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [59, 37, 87, 45, 38, 77, 72], ⟨569, true, (55289/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [60, 77, 44, 34, 39, 78, 73], ⟨579, true, (3939/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [60, 38, 88, 47, 101, 43, 96], ⟨16, true, (129469/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [18, 2, 89, 91, 19, 92], ⟨246, true, (16637/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,9, true⟩, [19, 3, 90, 92, 62, 81], ⟨469, false, (323553/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [61, 84, 87, 37, 5, 1, 93], ⟨267, true, (2599/25000)⟩⟩]
def state59 : List Endpoint := [⟨267, true, (2599/25000)⟩, ⟨469, false, (323553/500000)⟩, ⟨246, true, (16637/125000)⟩, ⟨16, true, (129469/1000000)⟩, ⟨579, true, (3939/31250)⟩, ⟨569, true, (55289/250000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨279, false, (634293/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [62, 85, 88, 38, 35, 34, 78], ⟨179, true, (96039/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,1, true⟩, [61, 78, 81, 86, 48, 33, 26], ⟨17, true, (126863/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [62, 79, 82, 87, 48, 30, 26], ⟨79, true, (31749/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,1, true⟩, [63, 80, 83, 88, 99, 23, 58], ⟨127, true, (195863/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [64, 81, 84, 89, 47, 31, 37], ⟨167, true, (176111/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [65, 82, 85, 90, 47, 10, 15], ⟨679, true, (98703/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [7, 0, 85, 87, 47, 12, 29], ⟨237, true, (149727/1000000)⟩⟩, ⟨.polynomial 57, [111, 109, 9], ⟨24, true, (39887/125000)⟩⟩]
def state60 : List Endpoint := [⟨24, true, (39887/125000)⟩, ⟨237, true, (149727/1000000)⟩, ⟨679, true, (98703/500000)⟩, ⟨167, true, (176111/1000000)⟩, ⟨127, true, (195863/500000)⟩, ⟨79, true, (31749/125000)⟩, ⟨17, true, (126863/500000)⟩, ⟨179, true, (96039/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 58, [112, 107, 8], ⟨27, true, (7249/25000)⟩⟩, ⟨.polynomial 59, [112, 111, 24], ⟨34, true, (364913/1000000)⟩⟩, ⟨.polynomial 60, [113, 13, 97], ⟨13, true, (315469/1000000)⟩⟩, ⟨.polynomial 61, [114, 110, 25], ⟨37, true, (39889/125000)⟩⟩, ⟨.polynomial 63, [113, 10, 94], ⟨14, true, (219863/500000)⟩⟩, ⟨.polynomial 64, [115, 111, 26], ⟨48, true, (369523/1000000)⟩⟩, ⟨.polynomial 65, [115, 11, 93], ⟨49, true, (54999/125000)⟩⟩, ⟨.polynomial 66, [114, 113, 27], ⟨78, true, (5112/15625)⟩⟩]
def state61 : List Endpoint := [⟨78, true, (5112/15625)⟩, ⟨49, true, (54999/125000)⟩, ⟨48, true, (369523/1000000)⟩, ⟨14, true, (219863/500000)⟩, ⟨37, true, (39889/125000)⟩, ⟨13, true, (315469/1000000)⟩, ⟨34, true, (364913/1000000)⟩, ⟨27, true, (7249/25000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 67, [114, 47, 26], ⟨89, true, (345017/1000000)⟩⟩, ⟨.polynomial 68, [23, 110, 104], ⟨123, true, (305209/1000000)⟩⟩, ⟨.polynomial 69, [24, 110, 48], ⟨239, true, (159587/500000)⟩⟩, ⟨.polynomial 71, [113, 111, 24], ⟨259, true, (101789/250000)⟩⟩, ⟨.polynomial 72, [105, 101, 31], ⟨456, true, (294829/1000000)⟩⟩, ⟨.polynomial 73, [103, 102, 16], ⟨146, true, (362111/1000000)⟩⟩, ⟨.polynomial 74, [103, 101, 16], ⟨469, true, (191703/500000)⟩⟩, ⟨.polynomial 1, [5, 60, 120, 119, 86], ⟨234, true, (62569/500000)⟩⟩]
def state62 : List Endpoint := [⟨234, true, (62569/500000)⟩, ⟨469, true, (191703/500000)⟩, ⟨146, true, (362111/1000000)⟩, ⟨456, true, (294829/1000000)⟩, ⟨259, true, (101789/250000)⟩, ⟨239, true, (159587/500000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨89, true, (345017/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨234, true, (62569/500000)⟩, ⟨469, true, (191703/500000)⟩, ⟨146, true, (362111/1000000)⟩, ⟨456, true, (294829/1000000)⟩, ⟨259, true, (101789/250000)⟩, ⟨239, true, (159587/500000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨89, true, (345017/1000000)⟩, ⟨78, true, (5112/15625)⟩, ⟨49, true, (54999/125000)⟩, ⟨48, true, (369523/1000000)⟩, ⟨14, true, (219863/500000)⟩, ⟨37, true, (39889/125000)⟩, ⟨13, true, (315469/1000000)⟩, ⟨34, true, (364913/1000000)⟩, ⟨27, true, (7249/25000)⟩, ⟨24, true, (39887/125000)⟩, ⟨237, true, (149727/1000000)⟩, ⟨167, true, (176111/1000000)⟩, ⟨127, true, (195863/500000)⟩, ⟨17, true, (126863/500000)⟩, ⟨179, true, (96039/1000000)⟩, ⟨267, true, (2599/25000)⟩, ⟨246, true, (16637/125000)⟩, ⟨16, true, (129469/1000000)⟩, ⟨579, true, (3939/31250)⟩, ⟨236, true, (119209/1000000)⟩, ⟨279, false, (634293/1000000)⟩, ⟨27, false, (549397/1000000)⟩, ⟨169, true, (9517/100000)⟩, ⟨689, true, (64547/500000)⟩, ⟨346, true, (178913/1000000)⟩, ⟨29, true, (11017/100000)⟩, ⟨278, true, (151017/1000000)⟩, ⟨489, true, (354377/1000000)⟩, ⟨349, true, (181923/500000)⟩, ⟨259, false, (187103/250000)⟩, ⟨245, true, (377083/1000000)⟩, ⟨45, true, (356701/1000000)⟩, ⟨156, true, (543/2500)⟩, ⟨257, true, (79483/500000)⟩, ⟨149, true, (24593/250000)⟩, ⟨138, true, (26161/250000)⟩, ⟨378, true, (95033/1000000)⟩, ⟨368, true, (95157/1000000)⟩, ⟨289, true, (159641/500000)⟩, ⟨128, true, (289059/1000000)⟩, ⟨127, false, (1297/2000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 26, 27, 28, 30, 31, 32, 33, 34, 39, 40, 41, 42, 43, 45, 46, 50, 51, 53, 58, 64, 72, 74, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 91, [87, 35, 5, 80, 58], ⟨389, true, (19249/200000)⟩⟩, ⟨.polynomial 6, [17, 73, 92, 87, 61], ⟨247, true, (1001/8000)⟩⟩, ⟨.polynomial 76, [16, 74, 93, 83, 62], ⟨347, true, (49547/500000)⟩⟩, ⟨.polynomial 7, [3, 37, 88, 83, 55], ⟨248, true, (131773/1000000)⟩⟩, ⟨.polynomial 14, [99, 45, 94, 90, 64], ⟨129, true, (12233/125000)⟩⟩, ⟨.polynomial 15, [18, 73, 95, 84, 64], ⟨139, true, (10609/100000)⟩⟩, ⟨.polynomial 16, [91, 74, 1, 79, 42], ⟨149, true, (98399/1000000)⟩⟩, ⟨.polynomial 77, [84, 17, 51, 18, 49, 99, 71], ⟨168, true, (51327/500000)⟩⟩]
def state63 : List Endpoint := [⟨168, true, (51327/500000)⟩, ⟨149, true, (98399/1000000)⟩, ⟨139, true, (10609/100000)⟩, ⟨129, true, (12233/125000)⟩, ⟨248, true, (131773/1000000)⟩, ⟨347, true, (49547/500000)⟩, ⟨247, true, (1001/8000)⟩, ⟨389, true, (19249/200000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 92, [45, 98, 12, 19, 57, 56, 63], ⟨15, true, (173537/1000000)⟩⟩, ⟨.polynomial 17, [2, 103, 4, 101, 94, 33, 65], ⟨69, true, (15417/125000)⟩⟩, ⟨.polynomial 78, [48, 92, 13, 42, 102, 14, 65], ⟨56, true, (59053/500000)⟩⟩, ⟨.polynomial 79, [4, 37, 6, 42, 96, 88, 67], ⟨369, true, (21399/200000)⟩⟩, ⟨.polynomial 80, [85, 29, 16, 9, 97, 90, 69], ⟨379, true, (172193/1000000)⟩⟩, ⟨.polynomial 27, [13, 52, 94, 97, 19, 16, 69], ⟨356, true, (36017/200000)⟩⟩, ⟨.polynomial 81, [24, 39, 21, 89, 23, 81, 64], ⟨57, true, (8581/50000)⟩⟩, ⟨.polynomial 82, [101, 40, 8, 55, 10, 90, 70], ⟨157, true, (128033/1000000)⟩⟩]
def state64 : List Endpoint := [⟨157, true, (128033/1000000)⟩, ⟨57, true, (8581/50000)⟩, ⟨356, true, (36017/200000)⟩, ⟨379, true, (172193/1000000)⟩, ⟨369, true, (21399/200000)⟩, ⟨56, true, (59053/500000)⟩, ⟨69, true, (15417/125000)⟩, ⟨15, true, (173537/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 29, [12, 41, 61, 91, 101, 83, 66], ⟨257, true, (159079/1000000)⟩⟩, ⟨.polynomial 83, [33, 85, 28, 21, 65, 66, 73], ⟨59, true, (33477/200000)⟩⟩, ⟨.polynomial 84, [55, 47, 91, 101, 22, 20, 73], ⟨156, true, (109511/500000)⟩⟩, ⟨.polynomial 32, [92, 52, 23, 89, 104, 86, 76], ⟨789, true, (168771/1000000)⟩⟩, ⟨.polynomial 36, [111, 5, 95], ⟨45, true, (17881/50000)⟩⟩, ⟨.polynomial 94, [45, 109, 13], ⟨18, true, (325123/1000000)⟩⟩, ⟨.polynomial 39, [110, 12, 52], ⟨89, true, (34543/100000)⟩⟩, ⟨.polynomial 40, [49, 105, 11], ⟨239, true, (79801/250000)⟩⟩]
def state65 : List Endpoint := [⟨239, true, (79801/250000)⟩, ⟨89, true, (34543/100000)⟩, ⟨18, true, (325123/1000000)⟩, ⟨45, true, (17881/50000)⟩, ⟨789, true, (168771/1000000)⟩, ⟨156, true, (109511/500000)⟩, ⟨59, true, (33477/200000)⟩, ⟨257, true, (159079/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 41, [22, 7, 99], ⟨245, true, (94301/250000)⟩⟩, ⟨.polynomial 86, [0, 80, 74], ⟨259, false, (748291/1000000)⟩⟩, ⟨.polynomial 42, [110, 109, 7], ⟨125, true, (202511/500000)⟩⟩, ⟨.polynomial 87, [24, 105, 102], ⟨345, true, (142547/500000)⟩⟩, ⟨.polynomial 88, [25, 15, 97], ⟨349, true, (364287/1000000)⟩⟩, ⟨.polynomial 48, [99, 98, 9], ⟨489, true, (354771/1000000)⟩⟩, ⟨.polynomial 89, [38, 58], ⟨278, true, (18933/125000)⟩⟩, ⟨.polynomial 90, [46, 58], ⟨29, true, (4407/40000)⟩⟩]
def state66 : List Endpoint := [⟨29, true, (4407/40000)⟩, ⟨278, true, (18933/125000)⟩, ⟨489, true, (354771/1000000)⟩, ⟨349, true, (364287/1000000)⟩, ⟨345, true, (142547/500000)⟩, ⟨125, true, (202511/500000)⟩, ⟨259, false, (748291/1000000)⟩, ⟨245, true, (94301/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [97, 116, 21, 126, 46, 32, 4], ⟨346, true, (89507/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [98, 117, 22, 127, 45, 50, 111], ⟨367, true, (26637/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,8, true⟩, [99, 118, 23, 128, 44, 30, 108], ⟨468, true, (183661/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 7,8, true⟩, [98, 21, 24, 128, 43, 78, 102], ⟨678, true, (70693/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [98, 113, 60, 129, 21, 114, 20], ⟨567, true, (54507/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [99, 114, 61, 130, 14, 36, 103], ⟨689, true, (64603/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [99, 4, 127, 131, 128, 32, 59], ⟨169, true, (5949/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [99, 111, 59, 130, 7, 94, 34], ⟨279, false, (158573/250000)⟩⟩]
def state67 : List Endpoint := [⟨279, false, (158573/250000)⟩, ⟨169, true, (5949/62500)⟩, ⟨689, true, (64603/500000)⟩, ⟨567, true, (54507/500000)⟩, ⟨678, true, (70693/500000)⟩, ⟨468, true, (183661/1000000)⟩, ⟨367, true, (26637/200000)⟩, ⟨346, true, (89507/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨279, false, (158573/250000)⟩, ⟨169, true, (5949/62500)⟩, ⟨689, true, (64603/500000)⟩, ⟨567, true, (54507/500000)⟩, ⟨678, true, (70693/500000)⟩, ⟨468, true, (183661/1000000)⟩, ⟨367, true, (26637/200000)⟩, ⟨346, true, (89507/500000)⟩, ⟨29, true, (4407/40000)⟩, ⟨278, true, (18933/125000)⟩, ⟨489, true, (354771/1000000)⟩, ⟨349, true, (364287/1000000)⟩, ⟨125, true, (202511/500000)⟩, ⟨259, false, (748291/1000000)⟩, ⟨245, true, (94301/250000)⟩, ⟨239, true, (79801/250000)⟩, ⟨89, true, (34543/100000)⟩, ⟨18, true, (325123/1000000)⟩, ⟨45, true, (17881/50000)⟩, ⟨156, true, (109511/500000)⟩, ⟨59, true, (33477/200000)⟩, ⟨257, true, (159079/1000000)⟩, ⟨69, true, (15417/125000)⟩, ⟨15, true, (173537/1000000)⟩, ⟨168, true, (51327/500000)⟩, ⟨149, true, (98399/1000000)⟩, ⟨139, true, (10609/100000)⟩, ⟨248, true, (131773/1000000)⟩, ⟨347, true, (49547/500000)⟩, ⟨247, true, (1001/8000)⟩, ⟨234, true, (62569/500000)⟩, ⟨469, true, (191703/500000)⟩, ⟨146, true, (362111/1000000)⟩, ⟨259, true, (101789/250000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨49, true, (54999/125000)⟩, ⟨14, true, (219863/500000)⟩, ⟨167, true, (176111/1000000)⟩, ⟨127, true, (195863/500000)⟩, ⟨267, true, (2599/25000)⟩, ⟨246, true, (16637/125000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨138, true, (26161/250000)⟩, ⟨378, true, (95033/1000000)⟩, ⟨289, true, (159641/500000)⟩, ⟨128, true, (289059/1000000)⟩, ⟨127, false, (1297/2000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (141208199/251000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 30, 31, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 46, 49, 51, 58, 59, 62, 63, 66, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [55, 32, 82, 40, 33, 72, 67], ⟨569, true, (222789/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [56, 72, 39, 30, 34, 73, 68], ⟨579, true, (126333/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [56, 33, 83, 42, 96, 38, 91], ⟨16, true, (129789/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [16, 2, 84, 86, 17, 87], ⟨246, true, (33283/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [17, 3, 85, 87, 59, 79, 29], ⟨146, false, (78881/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,9, true⟩, [18, 4, 86, 88, 59, 77], ⟨469, false, (647069/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [52, 43, 45, 88, 92, 48, 49], ⟨368, true, (47579/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [59, 81, 84, 35, 48, 3, 90], ⟨267, true, (51983/500000)⟩⟩]
def state68 : List Endpoint := [⟨267, true, (51983/500000)⟩, ⟨368, true, (47579/500000)⟩, ⟨469, false, (647069/1000000)⟩, ⟨146, false, (78881/125000)⟩, ⟨246, true, (33283/250000)⟩, ⟨16, true, (129789/1000000)⟩, ⟨579, true, (126333/1000000)⟩, ⟨569, true, (222789/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [60, 82, 85, 36, 34, 33, 75], ⟨179, true, (12007/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,1, true⟩, [59, 75, 78, 83, 45, 32, 26], ⟨17, true, (256167/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [60, 76, 79, 84, 45, 30, 26], ⟨79, true, (256517/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,1, true⟩, [61, 77, 80, 85, 96, 23, 56], ⟨127, true, (196043/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [62, 78, 81, 86, 44, 31, 36], ⟨167, true, (88493/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [63, 79, 82, 87, 44, 12, 15], ⟨679, true, (24749/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [9, 1, 84, 85, 93, 56, 7], ⟨378, true, (47517/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [9, 1, 83, 85, 45, 56, 30], ⟨237, true, (149767/1000000)⟩⟩]
def state69 : List Endpoint := [⟨237, true, (149767/1000000)⟩, ⟨378, true, (47517/500000)⟩, ⟨679, true, (24749/125000)⟩, ⟨167, true, (88493/500000)⟩, ⟨127, true, (196043/500000)⟩, ⟨79, true, (256517/1000000)⟩, ⟨17, true, (256167/1000000)⟩, ⟨179, true, (12007/125000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 57, [109, 107, 12], ⟨24, true, (79783/250000)⟩⟩, ⟨.polynomial 58, [110, 105, 9], ⟨27, true, (144983/500000)⟩⟩, ⟨.polynomial 59, [110, 109, 25], ⟨34, true, (182507/500000)⟩⟩, ⟨.polynomial 60, [111, 16, 95], ⟨13, true, (315789/1000000)⟩⟩, ⟨.polynomial 61, [112, 108, 26], ⟨37, true, (63837/200000)⟩⟩, ⟨.polynomial 63, [111, 11, 92], ⟨14, true, (442167/1000000)⟩⟩, ⟨.polynomial 64, [113, 109, 27], ⟨48, true, (369661/1000000)⟩⟩, ⟨.polynomial 65, [113, 12, 91], ⟨49, true, (442517/1000000)⟩⟩]
def state70 : List Endpoint := [⟨49, true, (442517/1000000)⟩, ⟨48, true, (369661/1000000)⟩, ⟨14, true, (442167/1000000)⟩, ⟨37, true, (63837/200000)⟩, ⟨13, true, (315789/1000000)⟩, ⟨34, true, (182507/500000)⟩, ⟨27, true, (144983/500000)⟩, ⟨24, true, (79783/250000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 66, [112, 111, 28], ⟨78, true, (163693/500000)⟩⟩, ⟨.polynomial 67, [112, 47, 27], ⟨89, true, (172771/500000)⟩⟩, ⟨.polynomial 71, [109, 107, 25], ⟨259, true, (408789/1000000)⟩⟩, ⟨.polynomial 72, [101, 97, 30], ⟨456, true, (147507/500000)⟩⟩, ⟨.polynomial 73, [99, 98, 15], ⟨146, true, (181493/500000)⟩⟩, ⟨.polynomial 74, [99, 97, 15], ⟨469, true, (47999/125000)⟩⟩, ⟨.polynomial 1, [64, 57, 116, 115, 83], ⟨234, true, (125189/1000000)⟩⟩, ⟨.polynomial 91, [117, 42, 46, 110, 88], ⟨389, true, (96311/1000000)⟩⟩]
def state71 : List Endpoint := [⟨389, true, (96311/1000000)⟩, ⟨234, true, (125189/1000000)⟩, ⟨469, true, (47999/125000)⟩, ⟨146, true, (181493/500000)⟩, ⟨456, true, (147507/500000)⟩, ⟨259, true, (408789/1000000)⟩, ⟨89, true, (172771/500000)⟩, ⟨78, true, (163693/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨389, true, (96311/1000000)⟩, ⟨234, true, (125189/1000000)⟩, ⟨469, true, (47999/125000)⟩, ⟨146, true, (181493/500000)⟩, ⟨456, true, (147507/500000)⟩, ⟨259, true, (408789/1000000)⟩, ⟨89, true, (172771/500000)⟩, ⟨78, true, (163693/500000)⟩, ⟨49, true, (442517/1000000)⟩, ⟨48, true, (369661/1000000)⟩, ⟨14, true, (442167/1000000)⟩, ⟨37, true, (63837/200000)⟩, ⟨13, true, (315789/1000000)⟩, ⟨34, true, (182507/500000)⟩, ⟨27, true, (144983/500000)⟩, ⟨24, true, (79783/250000)⟩, ⟨237, true, (149767/1000000)⟩, ⟨378, true, (47517/500000)⟩, ⟨127, true, (196043/500000)⟩, ⟨179, true, (12007/125000)⟩, ⟨368, true, (47579/500000)⟩, ⟨246, true, (33283/250000)⟩, ⟨16, true, (129789/1000000)⟩, ⟨579, true, (126333/1000000)⟩, ⟨279, false, (158573/250000)⟩, ⟨169, true, (5949/62500)⟩, ⟨689, true, (64603/500000)⟩, ⟨346, true, (89507/500000)⟩, ⟨29, true, (4407/40000)⟩, ⟨278, true, (18933/125000)⟩, ⟨489, true, (354771/1000000)⟩, ⟨259, false, (748291/1000000)⟩, ⟨245, true, (94301/250000)⟩, ⟨45, true, (17881/50000)⟩, ⟨156, true, (109511/500000)⟩, ⟨257, true, (159079/1000000)⟩, ⟨149, true, (98399/1000000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨138, true, (26161/250000)⟩, ⟨289, true, (159641/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 23, 25, 28, 29, 30, 32, 33, 34, 39, 40, 41, 42, 45, 46, 50, 51, 53, 57, 66, 73, 74, 76, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 6, [15, 64, 82, 77, 52], ⟨247, true, (125129/1000000)⟩⟩, ⟨.polynomial 76, [14, 65, 83, 73, 53], ⟨347, true, (49553/500000)⟩⟩, ⟨.polynomial 7, [3, 32, 78, 73, 47], ⟨248, true, (65927/500000)⟩⟩, ⟨.polynomial 14, [89, 39, 84, 80, 55], ⟨129, true, (97867/1000000)⟩⟩, ⟨.polynomial 15, [16, 64, 85, 74, 55], ⟨139, true, (21227/200000)⟩⟩, ⟨.polynomial 16, [81, 65, 1, 70, 36], ⟨149, true, (19683/200000)⟩⟩, ⟨.polynomial 77, [74, 15, 26, 16, 45, 89, 62], ⟨168, true, (25737/250000)⟩⟩, ⟨.polynomial 92, [39, 88, 12, 17, 49, 48, 54], ⟨15, true, (43877/250000)⟩⟩]
def state72 : List Endpoint := [⟨15, true, (43877/250000)⟩, ⟨168, true, (25737/250000)⟩, ⟨149, true, (19683/200000)⟩, ⟨139, true, (21227/200000)⟩, ⟨129, true, (97867/1000000)⟩, ⟨248, true, (65927/500000)⟩, ⟨347, true, (49553/500000)⟩, ⟨247, true, (125129/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 17, [2, 93, 4, 91, 84, 30, 56], ⟨69, true, (15449/125000)⟩⟩, ⟨.polynomial 78, [42, 82, 13, 37, 92, 14, 56], ⟨56, true, (59201/500000)⟩⟩, ⟨.polynomial 79, [4, 48, 6, 37, 86, 78, 58], ⟨369, true, (107009/1000000)⟩⟩, ⟨.polynomial 80, [76, 27, 16, 9, 87, 80, 60], ⟨379, true, (4311/25000)⟩⟩, ⟨.polynomial 27, [13, 46, 84, 87, 49, 16, 60], ⟨356, true, (180423/1000000)⟩⟩, ⟨.polynomial 81, [22, 36, 19, 80, 21, 72, 56], ⟨57, true, (43051/250000)⟩⟩, ⟨.polynomial 82, [91, 37, 8, 49, 10, 81, 61], ⟨157, true, (5131/40000)⟩⟩, ⟨.polynomial 29, [12, 38, 55, 82, 91, 74, 58], ⟨257, true, (39787/250000)⟩⟩]
def state73 : List Endpoint := [⟨257, true, (39787/250000)⟩, ⟨157, true, (5131/40000)⟩, ⟨57, true, (43051/250000)⟩, ⟨356, true, (180423/1000000)⟩, ⟨379, true, (4311/25000)⟩, ⟨369, true, (107009/1000000)⟩, ⟨56, true, (59201/500000)⟩, ⟨69, true, (15449/125000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 84, [48, 41, 81, 90, 21, 19, 63], ⟨156, true, (55031/250000)⟩⟩, ⟨.polynomial 32, [82, 46, 22, 79, 93, 76, 66], ⟨789, true, (169051/1000000)⟩⟩, ⟨.polynomial 36, [100, 4, 85], ⟨45, true, (89551/250000)⟩⟩, ⟨.polynomial 94, [41, 98, 12], ⟨18, true, (325737/1000000)⟩⟩, ⟨.polynomial 39, [99, 11, 46], ⟨89, true, (172899/500000)⟩⟩, ⟨.polynomial 40, [59, 94, 10], ⟨239, true, (159609/500000)⟩⟩, ⟨.polynomial 41, [21, 6, 89], ⟨245, true, (377277/1000000)⟩⟩, ⟨.polynomial 86, [0, 70, 65], ⟨259, false, (374109/500000)⟩⟩]
def state74 : List Endpoint := [⟨259, false, (374109/500000)⟩, ⟨245, true, (377277/1000000)⟩, ⟨239, true, (159609/500000)⟩, ⟨89, true, (172899/500000)⟩, ⟨18, true, (325737/1000000)⟩, ⟨45, true, (89551/250000)⟩, ⟨789, true, (169051/1000000)⟩, ⟨156, true, (55031/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 87, [22, 93, 91], ⟨345, true, (142553/500000)⟩⟩, ⟨.polynomial 88, [23, 13, 86], ⟨349, true, (182273/500000)⟩⟩, ⟨.polynomial 48, [88, 87, 8], ⟨489, true, (355051/1000000)⟩⟩, ⟨.polynomial 90, [41, 51], ⟨29, true, (55089/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [85, 103, 18, 113, 41, 29, 3], ⟨346, true, (179067/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [86, 104, 19, 114, 40, 45, 98], ⟨367, true, (66613/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,8, true⟩, [87, 105, 20, 115, 39, 27, 96], ⟨468, true, (91869/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 7,8, true⟩, [86, 18, 21, 115, 38, 48, 90], ⟨678, true, (70761/500000)⟩⟩]
def state75 : List Endpoint := [⟨678, true, (70761/500000)⟩, ⟨468, true, (91869/500000)⟩, ⟨367, true, (66613/500000)⟩, ⟨346, true, (179067/1000000)⟩, ⟨29, true, (55089/500000)⟩, ⟨489, true, (355051/1000000)⟩, ⟨349, true, (182273/500000)⟩, ⟨345, true, (142553/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨678, true, (70761/500000)⟩, ⟨468, true, (91869/500000)⟩, ⟨367, true, (66613/500000)⟩, ⟨346, true, (179067/1000000)⟩, ⟨29, true, (55089/500000)⟩, ⟨489, true, (355051/1000000)⟩, ⟨349, true, (182273/500000)⟩, ⟨259, false, (374109/500000)⟩, ⟨245, true, (377277/1000000)⟩, ⟨239, true, (159609/500000)⟩, ⟨89, true, (172899/500000)⟩, ⟨18, true, (325737/1000000)⟩, ⟨45, true, (89551/250000)⟩, ⟨156, true, (55031/250000)⟩, ⟨157, true, (5131/40000)⟩, ⟨57, true, (43051/250000)⟩, ⟨15, true, (43877/250000)⟩, ⟨168, true, (25737/250000)⟩, ⟨149, true, (19683/200000)⟩, ⟨139, true, (21227/200000)⟩, ⟨248, true, (65927/500000)⟩, ⟨247, true, (125129/1000000)⟩, ⟨389, true, (96311/1000000)⟩, ⟨234, true, (125189/1000000)⟩, ⟨469, true, (47999/125000)⟩, ⟨146, true, (181493/500000)⟩, ⟨259, true, (408789/1000000)⟩, ⟨14, true, (442167/1000000)⟩, ⟨378, true, (47517/500000)⟩, ⟨127, true, (196043/500000)⟩, ⟨179, true, (12007/125000)⟩, ⟨368, true, (47579/500000)⟩, ⟨246, true, (33283/250000)⟩, ⟨16, true, (129789/1000000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨138, true, (26161/250000)⟩, ⟨289, true, (159641/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨128, false, (52720221287/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 17, 18, 24, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 42, 49, 50, 51, 52, 53, 54, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [50, 64, 33, 79, 15, 65, 14], ⟨567, true, (109131/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [51, 65, 34, 80, 11, 23, 55], ⟨689, true, (129273/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [51, 4, 77, 81, 78, 21, 32], ⟨169, true, (11899/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [48, 28, 72, 35, 29, 64, 59], ⟨569, true, (111889/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [49, 64, 33, 25, 30, 65, 60], ⟨579, true, (63253/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [49, 29, 73, 37, 86, 32, 81], ⟨16, true, (2032/15625)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [13, 2, 74, 76, 14, 77], ⟨246, true, (66577/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,9, true⟩, [14, 3, 75, 77, 51, 68], ⟨469, false, (647047/1000000)⟩⟩]
def state76 : List Endpoint := [⟨469, false, (647047/1000000)⟩, ⟨246, true, (66577/500000)⟩, ⟨16, true, (2032/15625)⟩, ⟨579, true, (63253/500000)⟩, ⟨569, true, (111889/500000)⟩, ⟨169, true, (11899/125000)⟩, ⟨689, true, (129273/1000000)⟩, ⟨567, true, (109131/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 0,1, true⟩, [49, 63, 66, 71, 35, 24, 19], ⟨17, true, (128981/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [50, 64, 67, 72, 34, 22, 26], ⟨167, true, (35511/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [51, 65, 68, 73, 34, 6, 8], ⟨679, true, (24793/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [3, 0, 68, 70, 34, 46, 20], ⟨237, true, (149789/1000000)⟩⟩, ⟨.polynomial 57, [92, 90, 5], ⟨24, true, (159577/500000)⟩⟩, ⟨.polynomial 59, [92, 91, 16], ⟨34, true, (365067/1000000)⟩⟩, ⟨.polynomial 63, [91, 5, 74], ⟨14, true, (221981/500000)⟩⟩, ⟨.polynomial 64, [93, 89, 16], ⟨48, true, (184869/500000)⟩⟩]
def state77 : List Endpoint := [⟨48, true, (184869/500000)⟩, ⟨14, true, (221981/500000)⟩, ⟨34, true, (365067/1000000)⟩, ⟨24, true, (159577/500000)⟩, ⟨237, true, (149789/1000000)⟩, ⟨679, true, (24793/125000)⟩, ⟨167, true, (35511/200000)⟩, ⟨17, true, (128981/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 66, [91, 90, 16], ⟨78, true, (163761/500000)⟩⟩, ⟨.polynomial 71, [87, 85, 13], ⟨259, true, (204889/500000)⟩⟩, ⟨.polynomial 72, [81, 77, 17], ⟨456, true, (295131/1000000)⟩⟩, ⟨.polynomial 73, [79, 78, 9], ⟨146, true, (72711/200000)⟩⟩, ⟨.polynomial 74, [79, 77, 9], ⟨469, true, (48043/125000)⟩⟩, ⟨.polynomial 1, [55, 41, 94, 93, 64], ⟨234, true, (62609/500000)⟩⟩, ⟨.polynomial 91, [95, 28, 31, 88, 69], ⟨389, true, (1927/20000)⟩⟩, ⟨.polynomial 6, [10, 83, 100, 95, 71], ⟨247, true, (31283/250000)⟩⟩]
def state78 : List Endpoint := [⟨247, true, (31283/250000)⟩, ⟨389, true, (1927/20000)⟩, ⟨234, true, (62609/500000)⟩, ⟨469, true, (48043/125000)⟩, ⟨146, true, (72711/200000)⟩, ⟨456, true, (295131/1000000)⟩, ⟨259, true, (204889/500000)⟩, ⟨78, true, (163761/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨247, true, (31283/250000)⟩, ⟨389, true, (1927/20000)⟩, ⟨234, true, (62609/500000)⟩, ⟨469, true, (48043/125000)⟩, ⟨146, true, (72711/200000)⟩, ⟨456, true, (295131/1000000)⟩, ⟨259, true, (204889/500000)⟩, ⟨78, true, (163761/500000)⟩, ⟨48, true, (184869/500000)⟩, ⟨14, true, (221981/500000)⟩, ⟨34, true, (365067/1000000)⟩, ⟨237, true, (149789/1000000)⟩, ⟨246, true, (66577/500000)⟩, ⟨16, true, (2032/15625)⟩, ⟨579, true, (63253/500000)⟩, ⟨169, true, (11899/125000)⟩, ⟨689, true, (129273/1000000)⟩, ⟨346, true, (179067/1000000)⟩, ⟨29, true, (55089/500000)⟩, ⟨489, true, (355051/1000000)⟩, ⟨259, false, (374109/500000)⟩, ⟨245, true, (377277/1000000)⟩, ⟨45, true, (89551/250000)⟩, ⟨156, true, (55031/250000)⟩, ⟨149, true, (19683/200000)⟩, ⟨378, true, (47517/500000)⟩, ⟨368, true, (47579/500000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨138, true, (26161/250000)⟩, ⟨289, true, (159641/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 17, 18, 19, 21, 22, 27, 28, 29, 31, 32, 36, 37, 42, 52, 55, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 76, [10, 51, 68, 58, 40], ⟨347, true, (99113/1000000)⟩⟩, ⟨.polynomial 7, [3, 20, 63, 58, 36], ⟨248, true, (131909/1000000)⟩⟩, ⟨.polynomial 14, [74, 26, 69, 65, 42], ⟨129, true, (97869/1000000)⟩⟩, ⟨.polynomial 16, [65, 50, 0, 55, 23], ⟨149, true, (3937/40000)⟩⟩, ⟨.polynomial 77, [59, 12, 30, 13, 33, 73, 47], ⟨168, true, (2579/25000)⟩⟩, ⟨.polynomial 92, [26, 72, 11, 14, 37, 36, 41], ⟨15, true, (88427/500000)⟩⟩, ⟨.polynomial 17, [2, 77, 3, 75, 68, 19, 43], ⟨69, true, (61899/500000)⟩⟩, ⟨.polynomial 78, [29, 66, 12, 25, 76, 13, 43], ⟨56, true, (23717/200000)⟩⟩]
def state79 : List Endpoint := [⟨56, true, (23717/200000)⟩, ⟨69, true, (61899/500000)⟩, ⟨15, true, (88427/500000)⟩, ⟨168, true, (2579/25000)⟩, ⟨149, true, (3937/40000)⟩, ⟨129, true, (97869/1000000)⟩, ⟨248, true, (131909/1000000)⟩, ⟨347, true, (99113/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 79, [4, 36, 5, 25, 70, 63, 45], ⟨369, true, (107017/1000000)⟩⟩, ⟨.polynomial 80, [61, 20, 15, 8, 71, 65, 47], ⟨379, true, (172589/1000000)⟩⟩, ⟨.polynomial 27, [12, 33, 68, 71, 37, 15, 47], ⟨356, true, (45157/250000)⟩⟩, ⟨.polynomial 29, [9, 25, 41, 65, 73, 57, 44], ⟨257, true, (159191/1000000)⟩⟩, ⟨.polynomial 84, [33, 27, 64, 72, 18, 16, 48], ⟨156, true, (220811/1000000)⟩⟩, ⟨.polynomial 94, [26, 78, 8], ⟨18, true, (5097/15625)⟩⟩, ⟨.polynomial 39, [79, 7, 30], ⟨89, true, (346071/1000000)⟩⟩, ⟨.polynomial 40, [43, 74, 6], ⟨239, true, (159613/500000)⟩⟩]
def state80 : List Endpoint := [⟨239, true, (159613/500000)⟩, ⟨89, true, (346071/1000000)⟩, ⟨18, true, (5097/15625)⟩, ⟨156, true, (220811/1000000)⟩, ⟨257, true, (159191/1000000)⟩, ⟨356, true, (45157/250000)⟩, ⟨379, true, (172589/1000000)⟩, ⟨369, true, (107017/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 41, [16, 4, 70], ⟨245, true, (377323/1000000)⟩⟩, ⟨.polynomial 86, [0, 53, 49], ⟨259, false, (187043/250000)⟩⟩, ⟨.polynomial 87, [17, 74, 72], ⟨345, true, (285113/1000000)⟩⟩, ⟨.polynomial 88, [18, 9, 67], ⟨349, true, (182351/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [64, 81, 12, 91, 30, 22, 1], ⟨346, true, (22387/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,8, true⟩, [65, 82, 13, 92, 29, 19, 74], ⟨468, true, (183789/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 7,8, true⟩, [64, 11, 14, 92, 29, 47, 68], ⟨678, true, (28321/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [64, 78, 36, 93, 8, 24, 68], ⟨689, true, (3233/25000)⟩⟩]
def state81 : List Endpoint := [⟨689, true, (3233/25000)⟩, ⟨678, true, (28321/200000)⟩, ⟨468, true, (183789/1000000)⟩, ⟨346, true, (22387/125000)⟩, ⟨349, true, (182351/500000)⟩, ⟨345, true, (285113/1000000)⟩, ⟨259, false, (187043/250000)⟩, ⟨245, true, (377323/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨689, true, (3233/25000)⟩, ⟨678, true, (28321/200000)⟩, ⟨468, true, (183789/1000000)⟩, ⟨346, true, (22387/125000)⟩, ⟨349, true, (182351/500000)⟩, ⟨259, false, (187043/250000)⟩, ⟨245, true, (377323/1000000)⟩, ⟨239, true, (159613/500000)⟩, ⟨18, true, (5097/15625)⟩, ⟨156, true, (220811/1000000)⟩, ⟨15, true, (88427/500000)⟩, ⟨168, true, (2579/25000)⟩, ⟨149, true, (3937/40000)⟩, ⟨469, true, (48043/125000)⟩, ⟨146, true, (72711/200000)⟩, ⟨259, true, (204889/500000)⟩, ⟨14, true, (221981/500000)⟩, ⟨246, true, (66577/500000)⟩, ⟨368, true, (47579/500000)⟩, ⟨138, true, (26161/250000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 18, 19, 20, 27, 28, 30, 33, 36, 50, 53, 55, 56, 58, 60, 61, 63, 64, 65, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [24, 14, 44, 17, 15, 36, 31], ⟨569, true, (112197/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [24, 14, 44, 18, 57, 17, 52], ⟨16, true, (65119/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [7, 1, 45, 47, 8, 48], ⟨246, true, (8323/62500)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,1, true⟩, [25, 33, 36, 41, 19, 13, 11], ⟨17, true, (32403/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [26, 34, 37, 42, 18, 13, 15], ⟨167, true, (44483/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [27, 35, 38, 43, 18, 4, 5], ⟨679, true, (49641/250000)⟩⟩, ⟨.polynomial 59, [60, 59, 9], ⟨34, true, (45637/125000)⟩⟩, ⟨.polynomial 60, [61, 5, 46], ⟨13, true, (158119/500000)⟩⟩]
def state82 : List Endpoint := [⟨13, true, (158119/500000)⟩, ⟨34, true, (45637/125000)⟩, ⟨679, true, (49641/250000)⟩, ⟨167, true, (44483/250000)⟩, ⟨17, true, (32403/125000)⟩, ⟨246, true, (8323/62500)⟩, ⟨16, true, (65119/500000)⟩, ⟨569, true, (112197/500000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 63, [60, 4, 43], ⟨14, true, (55653/125000)⟩⟩, ⟨.polynomial 64, [62, 58, 11], ⟨48, true, (369789/1000000)⟩⟩, ⟨.polynomial 66, [60, 59, 11], ⟨78, true, (65521/200000)⟩⟩, ⟨.polynomial 71, [56, 54, 10], ⟨259, true, (205197/500000)⟩⟩, ⟨.polynomial 73, [47, 46, 7], ⟨146, true, (90983/250000)⟩⟩, ⟨.polynomial 74, [47, 45, 7], ⟨469, true, (96141/250000)⟩⟩, ⟨.polynomial 91, [62, 18, 21, 55, 39], ⟨389, true, (96373/1000000)⟩⟩, ⟨.polynomial 76, [8, 50, 67, 57, 41], ⟨347, true, (24779/250000)⟩⟩]
def state83 : List Endpoint := [⟨347, true, (24779/250000)⟩, ⟨389, true, (96373/1000000)⟩, ⟨469, true, (96141/250000)⟩, ⟨146, true, (90983/250000)⟩, ⟨259, true, (205197/500000)⟩, ⟨78, true, (65521/200000)⟩, ⟨48, true, (369789/1000000)⟩, ⟨14, true, (55653/125000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 14, [72, 28, 67, 63, 42], ⟨129, true, (9787/100000)⟩⟩, ⟨.polynomial 16, [63, 48, 0, 53, 22], ⟨149, true, (98431/1000000)⟩⟩, ⟨.polynomial 77, [57, 8, 36, 9, 37, 71, 46], ⟨168, true, (103309/1000000)⟩⟩, ⟨.polynomial 92, [25, 70, 7, 10, 40, 39, 42], ⟨15, true, (177761/1000000)⟩⟩, ⟨.polynomial 17, [2, 75, 3, 73, 66, 18, 44], ⟨69, true, (123949/1000000)⟩⟩, ⟨.polynomial 94, [19, 70, 2], ⟨18, true, (326547/1000000)⟩⟩, ⟨.polynomial 39, [71, 1, 22], ⟨89, true, (346269/1000000)⟩⟩, ⟨.polynomial 87, [7, 63, 61], ⟨345, true, (71279/250000)⟩⟩]
def state84 : List Endpoint := [⟨345, true, (71279/250000)⟩, ⟨89, true, (346269/1000000)⟩, ⟨18, true, (326547/1000000)⟩, ⟨69, true, (123949/1000000)⟩, ⟨15, true, (177761/1000000)⟩, ⟨168, true, (103309/1000000)⟩, ⟨149, true, (98431/1000000)⟩, ⟨129, true, (9787/100000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨345, true, (71279/250000)⟩, ⟨89, true, (346269/1000000)⟩, ⟨18, true, (326547/1000000)⟩, ⟨15, true, (177761/1000000)⟩, ⟨389, true, (96373/1000000)⟩, ⟨469, true, (96141/250000)⟩, ⟨146, true, (90983/250000)⟩, ⟨259, true, (205197/500000)⟩, ⟨78, true, (65521/200000)⟩, ⟨48, true, (369789/1000000)⟩, ⟨14, true, (55653/125000)⟩, ⟨13, true, (158119/500000)⟩, ⟨246, true, (8323/62500)⟩, ⟨16, true, (65119/500000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 4, 9, 10, 11, 12, 13, 14, 15, 16, 21, 22, 46, 47, 48, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 95, [0], ⟨135, false, (178721/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [18, 28, 14, 42, 2, 5, 19], ⟨689, true, (64677/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [18, 8, 33, 14, 9, 26, 22], ⟨569, true, (112393/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [18, 8, 33, 15, 45, 13, 41], ⟨16, true, (32593/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,1, true⟩, [18, 23, 25, 30, 14, 7, 6], ⟨17, true, (260089/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [19, 24, 26, 31, 10, 2, 3], ⟨679, true, (99353/500000)⟩⟩]
def state85 : List Endpoint := [⟨679, true, (99353/500000)⟩, ⟨17, true, (260089/1000000)⟩, ⟨16, true, (32593/250000)⟩, ⟨569, true, (112393/500000)⟩, ⟨689, true, (64677/500000)⟩, ⟨135, false, (178721/250000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-158119/500000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-369789/1000000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-55653/125000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-205197/500000),[])]
def factor5 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((178721/250000),[])]
def factor6 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((721/1000),[]), (1,[3, 10])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-112393/500000),[])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-32593/250000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-260089/1000000),[])]
def factor12 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-99353/500000),[])]
def factor13 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12]), ((-96141/250000),[])]
def factor18 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-65521/200000),[])]
def factor19 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-90983/250000),[])]
def factor20 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5]),(-1,[3])]
def factor23 : Polynomial := [(1,[2]),(-1,[4])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[6]), (-1,[1])]
def factor28 : Polynomial := [(1,[4]),(-1,[3])]
def factor29 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation30
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation30
def factor30 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (3,8,4,5) [7] false
end CoordinateRelation31
def factor31 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]
def factor32 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347/500),[])]
def factor37 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((907/1000),[]), (1,[3, 8])]
def factor39 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor40 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-93/1000),[])]
def factor41 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor42 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor43 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor44 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
namespace CoordinateRelation45
def rel : Relation := Relation.quad (0,8,4,7) [6] false
end CoordinateRelation45
def factor45 : Polynomial := [(1,[9]), (-1,[3, 8]), (1,[0, 8]), (-1,[11]), (1,[3, 10]), (-1,[0, 10]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state85, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (158119/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((158119/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (369789/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((369789/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (55653/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((55653/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (205197/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((205197/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (178721/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((178721/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (112393/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((112393/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (32593/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((32593/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (260089/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((260089/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (99353/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((99353/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨578, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨469, true, (96141/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,9) false hs (by decide) (by decide +kernel)
    change (((96141/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (65521/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((65521/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (90983/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((90983/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order.1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [7] false (by decide +kernel)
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
  · have he := hb (⟨124, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,8,4,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation45.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation45.rel.index facts true).getD [] = (CoordinateRelation45.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation45.rel.terms) hs (by decide +kernel) hr
    unfold factor45
    norm_num [CoordinateRelation45.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((152747/1000000),(72821/200000)), ((70821/500000),(82177/250000)), ((577421/1000000),(683983/1000000)), ((128571/250000),(62009/100000)), ((138009/250000),(62009/100000)), ((176549/250000),(809329/1000000)), ((225341/1000000),(214339/500000)), ((231643/1000000),(207941/500000)), ((751527/1000000),(220/251)), ((251963/500000),(626923/1000000)), ((832197/1000000),(228083/250000)), ((7689/50000),(55663/250000)), ((70821/500000),(6553/31250)), ((455581/500000),1)]

def box0 : Box := [((31/251),(431271/1000000)), ((31/251),(528279/1000000)), ((529671/1000000),(220/251)), ((483787/1000000),(220/251)), ((533899/1000000),(220/251)), ((568729/1000000),(220/251)), ((62473/500000),(110777/200000)), ((43301/200000),(580439/1000000)), ((17231/50000),(220/251)), ((419561/1000000),(156699/200000)), ((702049/1000000),1), ((31/251),(253353/500000)), ((31/251),(250363/500000)), ((719109/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(32231/62500)⟩, ⟨1,3,true,(483787/1000000)⟩, ⟨1,11,false,(253353/500000)⟩, ⟨2,0,false,(431271/1000000)⟩, ⟨2,5,true,(568729/1000000)⟩, ⟨3,12,false,(250363/500000)⟩, ⟨3,13,true,(719109/1000000)⟩, ⟨4,4,true,(533899/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(431271/1000000)), ((31/251),(528279/1000000)), ((529671/1000000),(220/251)), ((483787/1000000),(220/251)), ((533899/1000000),(678347/1000000)), ((568729/1000000),(166477/200000)), ((62473/500000),(110777/200000)), ((43301/200000),(580439/1000000)), ((17231/50000),(220/251)), ((419561/1000000),(156699/200000)), ((702049/1000000),1), ((31/251),(178431/500000)), ((31/251),(195723/500000)), ((196087/250000),1)]
def cutGroup1 : List Cut := [⟨4,12,false,(466101/1000000)⟩, ⟨5,4,false,(855333/1000000)⟩, ⟨6,4,false,(678347/1000000)⟩, ⟨6,11,false,(178431/500000)⟩, ⟨7,5,false,(166477/200000)⟩, ⟨7,12,false,(231353/500000)⟩, ⟨7,13,true,(196087/250000)⟩, ⟨8,12,false,(195723/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(431271/1000000)), ((31/251),(528279/1000000)), ((529671/1000000),(220/251)), ((483787/1000000),(220/251)), ((533899/1000000),(678347/1000000)), ((568729/1000000),(166477/200000)), ((43301/200000),(53679/100000)), ((43301/200000),(68953/125000)), ((156111/250000),(220/251)), ((419561/1000000),(778047/1000000)), ((702049/1000000),1), ((31/251),(178431/500000)), ((31/251),(195723/500000)), ((196087/250000),1)]
def cutGroup2 : List Cut := [⟨9,6,true,(22989/125000)⟩, ⟨10,6,false,(53679/100000)⟩, ⟨10,7,false,(68953/125000)⟩, ⟨11,8,true,(366901/1000000)⟩, ⟨12,8,true,(393813/1000000)⟩, ⟨13,9,false,(778047/1000000)⟩, ⟨14,6,true,(43301/200000)⟩, ⟨15,8,true,(156111/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(431271/1000000)), ((31/251),(528279/1000000)), ((533899/1000000),(220/251)), ((483787/1000000),(166477/200000)), ((533899/1000000),(678347/1000000)), ((568729/1000000),(166477/200000)), ((43301/200000),(509133/1000000)), ((43301/200000),(492131/1000000)), ((682583/1000000),(220/251)), ((462427/1000000),(778047/1000000)), ((702049/1000000),1), ((31/251),(178431/500000)), ((31/251),(195723/500000)), ((196087/250000),1)]
def cutGroup3 : List Cut := [⟨16,8,true,(682583/1000000)⟩, ⟨17,7,false,(34259/62500)⟩, ⟨18,9,true,(45111/100000)⟩, ⟨19,7,false,(492131/1000000)⟩, ⟨20,9,true,(462427/1000000)⟩, ⟨21,6,false,(509133/1000000)⟩, ⟨22,3,false,(166477/200000)⟩, ⟨23,2,true,(533899/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(431271/1000000)), ((131193/1000000),(451609/1000000)), ((558879/1000000),(848463/1000000)), ((483787/1000000),(678347/1000000)), ((533899/1000000),(678347/1000000)), ((568729/1000000),(166477/200000)), ((43301/200000),(509133/1000000)), ((43301/200000),(492131/1000000)), ((682583/1000000),(220/251)), ((462427/1000000),(778047/1000000)), ((702049/1000000),1), ((31/251),(178431/500000)), ((131193/1000000),(195723/500000)), ((196087/250000),1)]
def cutGroup4 : List Cut := [⟨24,2,false,(868807/1000000)⟩, ⟨25,12,true,(131193/1000000)⟩, ⟨26,1,true,(131193/1000000)⟩, ⟨27,1,false,(509133/1000000)⟩, ⟨28,3,false,(678347/1000000)⟩, ⟨29,1,false,(451609/1000000)⟩, ⟨30,2,true,(558879/1000000)⟩, ⟨31,2,false,(848463/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((64829/500000),(387161/1000000)), ((132341/1000000),(451609/1000000)), ((558879/1000000),(848463/1000000)), ((246647/500000),(678347/1000000)), ((533899/1000000),(678347/1000000)), ((287441/500000),(166477/200000)), ((43301/200000),(509133/1000000)), ((43301/200000),(492131/1000000)), ((682583/1000000),(220/251)), ((462427/1000000),(778047/1000000)), ((702049/1000000),1), ((64933/500000),(154279/500000)), ((132341/1000000),(195723/500000)), ((196087/250000),1)]
def cutGroup5 : List Cut := [⟨32,0,true,(64829/500000)⟩, ⟨33,1,true,(132341/1000000)⟩, ⟨1,3,true,(246647/500000)⟩, ⟨1,11,false,(154279/500000)⟩, ⟨2,0,false,(387161/1000000)⟩, ⟨2,5,true,(287441/500000)⟩, ⟨34,12,true,(132341/1000000)⟩, ⟨35,11,true,(64933/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((64829/500000),(387161/1000000)), ((132341/1000000),(451609/1000000)), ((558879/1000000),(830441/1000000)), ((499849/1000000),(678347/1000000)), ((108547/200000),(62009/100000)), ((696387/1000000),(166477/200000)), ((43301/200000),(509133/1000000)), ((43301/200000),(492131/1000000)), ((682583/1000000),(220/251)), ((462427/1000000),(778047/1000000)), ((780427/1000000),1), ((64933/500000),(154279/500000)), ((132341/1000000),(267953/1000000)), ((799853/1000000),1)]
def cutGroup6 : List Cut := [⟨3,13,true,(799853/1000000)⟩, ⟨36,5,true,(696387/1000000)⟩, ⟨4,4,true,(108547/200000)⟩, ⟨4,12,false,(267953/1000000)⟩, ⟨37,2,false,(830441/1000000)⟩, ⟨37,10,true,(780427/1000000)⟩, ⟨6,3,true,(499849/1000000)⟩, ⟨6,4,false,(62009/100000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((64829/500000),(387161/1000000)), ((132341/1000000),(451609/1000000)), ((558879/1000000),(830441/1000000)), ((499849/1000000),(678347/1000000)), ((108547/200000),(62009/100000)), ((696387/1000000),(809329/1000000)), ((43301/200000),(493379/1000000)), ((43301/200000),(239349/500000)), ((682583/1000000),(220/251)), ((462427/1000000),(87787/125000)), ((780427/1000000),(228083/250000)), ((64933/500000),(55663/250000)), ((132341/1000000),(267953/1000000)), ((455581/500000),1)]
def cutGroup7 : List Cut := [⟨6,10,false,(228083/250000)⟩, ⟨6,11,false,(55663/250000)⟩, ⟨7,5,false,(809329/1000000)⟩, ⟨7,13,true,(455581/500000)⟩, ⟨10,6,false,(493379/1000000)⟩, ⟨10,7,false,(24317/50000)⟩, ⟨38,9,false,(87787/125000)⟩, ⟨39,7,false,(239349/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((64829/500000),(387161/1000000)), ((132341/1000000),(451609/1000000)), ((558879/1000000),(830441/1000000)), ((499849/1000000),(667583/1000000)), ((108547/200000),(62009/100000)), ((696387/1000000),(809329/1000000)), ((225341/1000000),(493379/1000000)), ((231643/1000000),(207941/500000)), ((751527/1000000),(220/251)), ((125939/250000),(626923/1000000)), ((780427/1000000),(228083/250000)), ((64933/500000),(55663/250000)), ((132341/1000000),(267953/1000000)), ((455581/500000),1)]
def cutGroup8 : List Cut := [⟨40,9,true,(125939/250000)⟩, ⟨13,9,false,(626923/1000000)⟩, ⟨41,7,false,(437827/1000000)⟩, ⟨42,7,true,(231643/1000000)⟩, ⟨14,6,true,(225341/1000000)⟩, ⟨16,8,true,(751527/1000000)⟩, ⟨19,7,false,(207941/500000)⟩, ⟨20,3,false,(667583/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((66609/500000),(387161/1000000)), ((137551/1000000),(412749/1000000)), ((558879/1000000),(412981/500000)), ((499849/1000000),(62009/100000)), ((108547/200000),(62009/100000)), ((696387/1000000),(809329/1000000)), ((225341/1000000),(214339/500000)), ((231643/1000000),(207941/500000)), ((751527/1000000),(220/251)), ((125939/250000),(626923/1000000)), ((780427/1000000),(228083/250000)), ((66609/500000),(55663/250000)), ((137551/1000000),(267953/1000000)), ((455581/500000),1)]
def cutGroup9 : List Cut := [⟨21,6,false,(214339/500000)⟩, ⟨43,0,true,(66609/500000)⟩, ⟨44,1,false,(412749/1000000)⟩, ⟨44,11,true,(66609/500000)⟩, ⟨24,2,false,(412981/500000)⟩, ⟨25,12,true,(137551/1000000)⟩, ⟨26,1,true,(137551/1000000)⟩, ⟨28,3,false,(62009/100000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((152747/1000000),(77129/200000)), ((70821/500000),(50011/125000)), ((577421/1000000),(933/1250)), ((128571/250000),(62009/100000)), ((108547/200000),(62009/100000)), ((696387/1000000),(809329/1000000)), ((225341/1000000),(214339/500000)), ((231643/1000000),(207941/500000)), ((751527/1000000),(220/251)), ((251963/500000),(626923/1000000)), ((780427/1000000),(228083/250000)), ((66609/500000),(55663/250000)), ((137551/1000000),(267953/1000000)), ((455581/500000),1)]
def cutGroup10 : List Cut := [⟨29,1,false,(50011/125000)⟩, ⟨30,2,true,(577421/1000000)⟩, ⟨45,9,true,(251963/500000)⟩, ⟨31,2,false,(933/1250)⟩, ⟨32,0,true,(152747/1000000)⟩, ⟨33,1,true,(70821/500000)⟩, ⟨0,0,false,(77129/200000)⟩, ⟨1,3,true,(128571/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((152747/1000000),(72821/200000)), ((70821/500000),(82177/250000)), ((577421/1000000),(683983/1000000)), ((128571/250000),(62009/100000)), ((138009/250000),(62009/100000)), ((176549/250000),(809329/1000000)), ((225341/1000000),(214339/500000)), ((231643/1000000),(207941/500000)), ((751527/1000000),(220/251)), ((251963/500000),(626923/1000000)), ((780427/1000000),(228083/250000)), ((7689/50000),(55663/250000)), ((70821/500000),(6553/31250)), ((455581/500000),1)]
def cutGroup11 : List Cut := [⟨2,0,false,(72821/200000)⟩, ⟨34,12,true,(70821/500000)⟩, ⟨35,1,false,(82177/250000)⟩, ⟨35,11,true,(7689/50000)⟩, ⟨36,5,true,(176549/250000)⟩, ⟨4,4,true,(138009/250000)⟩, ⟨4,12,false,(6553/31250)⟩, ⟨37,2,false,(683983/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨37,10,true,(832197/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state85, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state85, e.Holds (areaVars W)) : False := by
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
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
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
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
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
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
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
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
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
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  exact coordinate_false p hbox hs hstate85


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRppmmm.bounds_hold p hc  hEHQ hACP hAEP hAPR hBHP
  exact Stage0.excluded p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rppmmmpmm
