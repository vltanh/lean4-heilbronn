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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFlowxBoundsRppmmm

/-! The scalar contradiction of the AB/EF route Rppmmmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rppmmmmpm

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

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (5,6,2) true, Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (4,6,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,2,8) true, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-983150879/12500000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-34141702387/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (2,1,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((3326748727/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,6,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-624158807/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (3,5,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((2322464931/171875000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-3656605831/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (5,6,8) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  let tb14 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,8) true) :: tb6
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 5, .central true, .hull 4, false, true⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .hull 6, .central true, .hull 4, false, true⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht6 (by rfl)
  let tb19 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,6,2) true) :: tb14
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht14 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (0,4,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb21 := (Bracket.fact (0,4,6) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨158, false, (51562444587/62500000000)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨146, false, (327849/500000)⟩, ⟨145, false, (34992459947/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (32756849233/62500000000)⟩, ⟨134, false, (436601/500000)⟩, ⟨345, false, (34974194801/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨128, false, (6482637257/7812500000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (10185464729/15625000000)⟩, ⟨89, false, (109437/125000)⟩, ⟨18, false, (374349/500000)⟩, ⟨58, false, (109437/125000)⟩, ⟨14, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (27205555051/50000000000)⟩, ⟨37, false, (1072581290171/1568750000000)⟩, ⟨13, false, (20490741213/31250000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (63399/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (8247685593/62500000000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (28738987469/100000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (7411619961/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (51562444587/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((51562444587/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (29078952967/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((29078952967/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (327849/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((327849/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (34992459947/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((34992459947/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (32756849233/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((32756849233/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (436601/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((436601/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (34974194801/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((34974194801/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (56931459649/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((56931459649/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (6482637257/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((6482637257/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (52103996123/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((52103996123/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (415729363837/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((415729363837/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (54071156947/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((54071156947/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (436601/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((436601/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (10185464729/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((10185464729/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (109437/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((109437/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (374349/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((374349/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (109437/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((109437/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (374349/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((374349/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (27205555051/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((27205555051/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (1072581290171/1568750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((1072581290171/1568750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (20490741213/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((20490741213/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (54737/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((54737/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (152194419871/275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((152194419871/275000000000))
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
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (63399/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-63399/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (27525805199/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-27525805199/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (8247685593/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-8247685593/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (27507540053/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-27507540053/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (28738987469/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-28738987469/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (7411619961/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-7411619961/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,1,9⟩
def clause : Clause := [[(-1,[234, 129]), (-1,[123, 249]), (1,[239, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(-1,[35, 578]), (1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(-1,[135, 578]), (-1,[357, 158]), (1,[358, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 4 2 5 1 6
def clause : Clause := [[(-1,[125, 46]), (1,[156, 24]), (-1,[126, 45]), (-1,[256, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 4 3 5 7 8
def clause : Clause := [[(-1,[357, 48]), (-1,[578, 34]), (1,[378, 45]), (-1,[358, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 4 3 5 7 9
def clause : Clause := [[(-1,[357, 49]), (-1,[579, 34]), (1,[379, 45]), (-1,[359, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 6 3 5 7 8
def clause : Clause := [[(-1,[357, 68]), (-1,[578, 36]), (1,[378, 56]), (-1,[358, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(1,[256, 89]), (-1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 4 3 5 1 7
def clause : Clause := [[(-1,[135, 247]), (-1,[157, 234]), (1,[137, 245]), (-1,[357, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 6 0 5 8 9
def clause : Clause := [[(-1,[58, 269]), (-1,[589, 26]), (1,[89, 256]), (-1,[59, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 9 0 3 5 8
def clause : Clause := [[(1,[35, 289]), (-1,[358, 29]), (-1,[58, 239]), (-1,[38, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(-1,[46, 289]), (1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 9 0 6 7 8
def clause : Clause := [[(-1,[67, 289]), (1,[678, 29]), (-1,[78, 269]), (-1,[68, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 4 2 1 6 9
def clause : Clause := [[(-1,[126, 349]), (-1,[169, 234]), (-1,[269, 134]), (1,[129, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (1,[17, 345]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(-1,[146, 357]), (1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 1 2 3 5 8
def clause : Clause := [[(-1,[235, 148]), (-1,[358, 124]), (1,[258, 134]), (-1,[238, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (-1,[134, 267]), (1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 9 0 2 5 8
def clause : Clause := [[(1,[25, 689]), (-1,[258, 69]), (-1,[58, 269]), (-1,[28, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [[(-1,[357]), (-1,[378]), (1,[358]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.supportPent (2,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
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
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [[(1,[56, 78]), (-1,[57, 68]), (-1,[58, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (-1,[469, 12]), (1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 5 8 0 3 4 7
def clause : Clause := [[(-1,[34, 578]), (1,[347, 58]), (-1,[47, 358]), (-1,[37, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C84

namespace C85
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨0,1,6,7,8⟩
def clause : Clause := [[(1,[16, 78]), (-1,[17, 68]), (-1,[18, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C90

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C60.terms (by
      have hS := p.triangle_spread (i := 3) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C61.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C84.terms (by
      have h := p.upper_area.1
      norm_num [C84.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    signed_clause hs C90.terms (by
      have h := p.upper_area.2
      norm_num [C90.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [83, 79, 52], ⟨34, true, (158981/500000)⟩⟩, ⟨.polynomial 1, [6, 49, 32], ⟨378, false, (33811/100000)⟩⟩, ⟨.polynomial 2, [92, 77, 91, 84, 26], ⟨28, true, (51661/500000)⟩⟩, ⟨.polynomial 3, [70, 66, 68, 67, 12], ⟨234, true, (27263/250000)⟩⟩, ⟨.polynomial 4, [0, 62, 71, 66, 17], ⟨239, true, (123987/1000000)⟩⟩, ⟨.polynomial 5, [69, 61, 67, 64, 13], ⟨246, true, (158943/1000000)⟩⟩, ⟨.polynomial 6, [73, 53, 71, 55, 10], ⟨235, true, (172173/1000000)⟩⟩, ⟨.polynomial 7, [6, 47, 85, 60, 26], ⟨347, true, (18833/200000)⟩⟩]
def state0 : List Endpoint := [⟨347, true, (18833/200000)⟩, ⟨235, true, (172173/1000000)⟩, ⟨246, true, (158943/1000000)⟩, ⟨239, true, (123987/1000000)⟩, ⟨234, true, (27263/250000)⟩, ⟨28, true, (51661/500000)⟩, ⟨378, false, (33811/100000)⟩, ⟨34, true, (158981/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [4, 47, 72, 59, 14], ⟨248, true, (108757/1000000)⟩⟩, ⟨.polynomial 9, [73, 47, 3, 49, 11], ⟨247, true, (4839/40000)⟩⟩, ⟨.polynomial 10, [94, 41, 85, 58, 15], ⟨57, true, (41463/200000)⟩⟩, ⟨.polynomial 11, [86, 53, 85, 54, 31], ⟨589, true, (106073/1000000)⟩⟩, ⟨.polynomial 12, [66, 45, 61, 54, 15], ⟨359, true, (119499/1000000)⟩⟩, ⟨.polynomial 13, [62, 44, 61, 47, 18], ⟨157, true, (25531/200000)⟩⟩, ⟨.polynomial 14, [78, 47, 72, 59, 25], ⟨149, true, (30043/250000)⟩⟩, ⟨.polynomial 15, [12, 62, 90, 80, 25], ⟨38, true, (55999/500000)⟩⟩]
def state1 : List Endpoint := [⟨38, true, (55999/500000)⟩, ⟨149, true, (30043/250000)⟩, ⟨157, true, (25531/200000)⟩, ⟨359, true, (119499/1000000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨57, true, (41463/200000)⟩, ⟨247, true, (4839/40000)⟩, ⟨248, true, (108757/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [78, 49, 74, 58, 17], ⟨259, true, (12269/125000)⟩⟩, ⟨.polynomial 17, [78, 96, 76, 98, 77, 97, 44], ⟨156, true, (113943/1000000)⟩⟩, ⟨.polynomial 18, [77, 94, 74, 98, 76, 97, 45], ⟨169, true, (112813/1000000)⟩⟩, ⟨.polynomial 19, [67, 96, 50, 18, 66, 97, 39], ⟨378, true, (7379/62500)⟩⟩, ⟨.polynomial 20, [68, 96, 50, 19, 7, 98, 40], ⟨379, true, (48283/500000)⟩⟩, ⟨.polynomial 21, [69, 91, 52, 104, 68, 92, 19], ⟨56, true, (63951/500000)⟩⟩, ⟨.polynomial 22, [54, 19, 78, 97, 5, 92, 38], ⟨256, true, (47561/500000)⟩⟩, ⟨.polynomial 23, [72, 93, 5, 7, 69, 98, 40], ⟨356, true, (39489/250000)⟩⟩]
def state2 : List Endpoint := [⟨356, true, (39489/250000)⟩, ⟨256, true, (47561/500000)⟩, ⟨56, true, (63951/500000)⟩, ⟨379, true, (48283/500000)⟩, ⟨378, true, (7379/62500)⟩, ⟨169, true, (112813/1000000)⟩, ⟨156, true, (113943/1000000)⟩, ⟨259, true, (12269/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [73, 14, 10, 20, 72, 88, 38], ⟨137, true, (19093/100000)⟩⟩, ⟨.polynomial 25, [72, 112, 100, 91, 9, 2, 49], ⟨268, true, (57743/500000)⟩⟩, ⟨.polynomial 26, [101, 82, 14, 113, 100, 0, 42], ⟨256, true, (19451/200000)⟩⟩, ⟨.polynomial 27, [74, 112, 102, 22, 11, 10, 51], ⟨289, true, (199683/1000000)⟩⟩, ⟨.polynomial 28, [107, 0, 98, 90, 105, 84, 53], ⟨468, true, (63661/500000)⟩⟩, ⟨.polynomial 29, [100, 1, 97, 85, 99, 84, 54], ⟨678, true, (48033/500000)⟩⟩, ⟨.polynomial 30, [89, 80, 11, 26, 86, 83, 38], ⟨346, true, (3477/25000)⟩⟩, ⟨.polynomial 31, [111, 79, 71, 115, 109, 80, 38], ⟨17, true, (39679/200000)⟩⟩]
def state3 : List Endpoint := [⟨17, true, (39679/200000)⟩, ⟨346, true, (3477/25000)⟩, ⟨678, true, (48033/500000)⟩, ⟨468, true, (63661/500000)⟩, ⟨289, true, (199683/1000000)⟩, ⟨256, true, (19451/200000)⟩, ⟨268, true, (57743/500000)⟩, ⟨137, true, (19093/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [73, 80, 70, 81, 72, 8, 39], ⟨167, true, (145813/1000000)⟩⟩, ⟨.polynomial 33, [26, 72, 80, 97, 98, 78, 39], ⟨258, true, (145129/500000)⟩⟩, ⟨.polynomial 34, [30, 20, 98, 82, 101, 78, 40], ⟨257, true, (119571/1000000)⟩⟩, ⟨.polynomial 35, [82, 108, 110, 81, 19, 17, 59], ⟨168, true, (117893/1000000)⟩⟩, ⟨.polynomial 36, [32, 3, 89, 93, 103, 74, 49], ⟨367, true, (94799/1000000)⟩⟩, ⟨.polynomial 37, [3, 106, 112, 93, 34, 69, 63], ⟨689, true, (73293/500000)⟩⟩, ⟨.polynomial 38, [34, 19, 91, 94, 105, 75, 51], ⟨369, true, (37527/250000)⟩⟩, ⟨.polynomial 39, [35, 67, 103, 18, 106, 74, 45], ⟨279, true, (118077/1000000)⟩⟩]
def state4 : List Endpoint := [⟨279, true, (118077/1000000)⟩, ⟨369, true, (37527/250000)⟩, ⟨689, true, (73293/500000)⟩, ⟨367, true, (94799/1000000)⟩, ⟨168, true, (117893/1000000)⟩, ⟨257, true, (119571/1000000)⟩, ⟨258, true, (145129/500000)⟩, ⟨167, true, (145813/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨279, true, (118077/1000000)⟩, ⟨369, true, (37527/250000)⟩, ⟨689, true, (73293/500000)⟩, ⟨367, true, (94799/1000000)⟩, ⟨168, true, (117893/1000000)⟩, ⟨257, true, (119571/1000000)⟩, ⟨167, true, (145813/1000000)⟩, ⟨17, true, (39679/200000)⟩, ⟨346, true, (3477/25000)⟩, ⟨678, true, (48033/500000)⟩, ⟨468, true, (63661/500000)⟩, ⟨256, true, (19451/200000)⟩, ⟨137, true, (19093/100000)⟩, ⟨56, true, (63951/500000)⟩, ⟨379, true, (48283/500000)⟩, ⟨378, true, (7379/62500)⟩, ⟨169, true, (112813/1000000)⟩, ⟨259, true, (12269/125000)⟩, ⟨38, true, (55999/500000)⟩, ⟨149, true, (30043/250000)⟩, ⟨157, true, (25531/200000)⟩, ⟨359, true, (119499/1000000)⟩, ⟨57, true, (41463/200000)⟩, ⟨247, true, (4839/40000)⟩, ⟨248, true, (108757/1000000)⟩, ⟨347, true, (18833/200000)⟩, ⟨235, true, (172173/1000000)⟩, ⟨246, true, (158943/1000000)⟩, ⟨234, true, (27263/250000)⟩, ⟨158, false, (51562444587/62500000000)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨145, false, (34992459947/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (32756849233/62500000000)⟩, ⟨134, false, (436601/500000)⟩, ⟨345, false, (34974194801/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨128, false, (6482637257/7812500000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (10185464729/15625000000)⟩, ⟨89, false, (109437/125000)⟩, ⟨18, false, (374349/500000)⟩, ⟨58, false, (109437/125000)⟩, ⟨14, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (27205555051/50000000000)⟩, ⟨37, false, (1072581290171/1568750000000)⟩, ⟨13, false, (20490741213/31250000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (63399/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (7411619961/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 15, 18, 19, 20, 21, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 73, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 88, 89, 91, 93, 96, 99, 104, 105, 107, 109, 110, 111, 112, 113, 114, 118, 119, 123, 124, 125, 126, 127, 128, 130] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [92, 87, 27], ⟨24, true, (344943/1000000)⟩⟩, ⟨.polynomial 41, [89, 88, 9], ⟨34, true, (8127/25000)⟩⟩, ⟨.polynomial 42, [90, 84, 5], ⟨37, true, (280799/1000000)⟩⟩, ⟨.polynomial 43, [91, 83, 4], ⟨39, true, (84027/250000)⟩⟩, ⟨.polynomial 44, [90, 11, 69], ⟨14, true, (76879/200000)⟩⟩, ⟨.polynomial 45, [92, 86, 15], ⟨48, true, (156661/500000)⟩⟩, ⟨.polynomial 46, [28, 52, 64], ⟨78, false, (575181/1000000)⟩⟩, ⟨.polynomial 47, [89, 88, 16], ⟨78, true, (141033/500000)⟩⟩]
def state5 : List Endpoint := [⟨78, true, (141033/500000)⟩, ⟨78, false, (575181/1000000)⟩, ⟨48, true, (156661/500000)⟩, ⟨14, true, (76879/200000)⟩, ⟨39, true, (84027/250000)⟩, ⟨37, true, (280799/1000000)⟩, ⟨34, true, (8127/25000)⟩, ⟨24, true, (344943/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [89, 88, 10], ⟨89, true, (166293/500000)⟩⟩, ⟨.polynomial 49, [50, 32, 74], ⟨127, false, (659227/1000000)⟩⟩, ⟨.polynomial 50, [33, 10, 70], ⟨249, true, (83013/250000)⟩⟩, ⟨.polynomial 51, [87, 86, 27], ⟨129, true, (298813/1000000)⟩⟩, ⟨.polynomial 52, [37, 26, 72], ⟨349, true, (283731/1000000)⟩⟩, ⟨.polynomial 53, [84, 28, 71], ⟨358, true, (4751/15625)⟩⟩, ⟨.polynomial 54, [79, 77, 20], ⟨146, true, (331813/1000000)⟩⟩, ⟨.polynomial 55, [35, 73, 71], ⟨158, true, (62731/200000)⟩⟩]
def state6 : List Endpoint := [⟨158, true, (62731/200000)⟩, ⟨146, true, (331813/1000000)⟩, ⟨358, true, (4751/15625)⟩, ⟨349, true, (283731/1000000)⟩, ⟨129, true, (298813/1000000)⟩, ⟨249, true, (83013/250000)⟩, ⟨127, false, (659227/1000000)⟩, ⟨89, true, (166293/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [107, 9], ⟨28, true, (30533/250000)⟩⟩, ⟨.polynomial 57, [12, 65], ⟨15, true, (1001/8000)⟩⟩, ⟨.polynomial 58, [97, 8], ⟨237, true, (9921/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [73, 30, 32, 111, 102, 7, 78], ⟨169, true, (2623/20000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [73, 95, 100, 112, 109, 46, 41], ⟨356, true, (187979/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [74, 96, 101, 113, 18, 2, 35], ⟨367, true, (127969/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [75, 97, 102, 114, 44, 27, 79], ⟨567, true, (58337/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [74, 93, 107, 111, 17, 96, 87], ⟨468, true, (150629/1000000)⟩⟩]
def state7 : List Endpoint := [⟨468, true, (150629/1000000)⟩, ⟨567, true, (58337/500000)⟩, ⟨367, true, (127969/1000000)⟩, ⟨356, true, (187979/1000000)⟩, ⟨169, true, (2623/20000)⟩, ⟨237, true, (9921/100000)⟩, ⟨15, true, (1001/8000)⟩, ⟨28, true, (30533/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [75, 94, 108, 112, 16, 39, 80], ⟨678, true, (12337/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [75, 3, 107, 113, 7, 97, 45], ⟨156, true, (84177/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [73, 91, 33, 112, 25, 103], ⟨247, true, (32263/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [74, 92, 34, 113, 25, 101], ⟨347, true, (95049/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [73, 32, 109, 112, 122, 107, 106], ⟨236, true, (14513/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [72, 99, 105, 0, 46, 50, 88], ⟨569, true, (19503/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [72, 98, 35, 3, 108, 103, 16], ⟨378, true, (5299/40000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [67, 11, 106, 107, 108, 20], ⟨246, true, (16761/100000)⟩⟩]
def state8 : List Endpoint := [⟨246, true, (16761/100000)⟩, ⟨378, true, (5299/40000)⟩, ⟨569, true, (19503/200000)⟩, ⟨236, true, (14513/125000)⟩, ⟨347, true, (95049/1000000)⟩, ⟨247, true, (32263/250000)⟩, ⟨156, true, (84177/500000)⟩, ⟨678, true, (12337/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨246, true, (16761/100000)⟩, ⟨378, true, (5299/40000)⟩, ⟨569, true, (19503/200000)⟩, ⟨236, true, (14513/125000)⟩, ⟨347, true, (95049/1000000)⟩, ⟨156, true, (84177/500000)⟩, ⟨678, true, (12337/100000)⟩, ⟨468, true, (150629/1000000)⟩, ⟨567, true, (58337/500000)⟩, ⟨367, true, (127969/1000000)⟩, ⟨356, true, (187979/1000000)⟩, ⟨169, true, (2623/20000)⟩, ⟨15, true, (1001/8000)⟩, ⟨28, true, (30533/250000)⟩, ⟨158, true, (62731/200000)⟩, ⟨146, true, (331813/1000000)⟩, ⟨349, true, (283731/1000000)⟩, ⟨89, true, (166293/500000)⟩, ⟨14, true, (76879/200000)⟩, ⟨39, true, (84027/250000)⟩, ⟨369, true, (37527/250000)⟩, ⟨167, true, (145813/1000000)⟩, ⟨256, true, (19451/200000)⟩, ⟨137, true, (19093/100000)⟩, ⟨38, true, (55999/500000)⟩, ⟨149, true, (30043/250000)⟩, ⟨359, true, (119499/1000000)⟩, ⟨57, true, (41463/200000)⟩, ⟨248, true, (108757/1000000)⟩, ⟨234, true, (27263/250000)⟩, ⟨158, false, (51562444587/62500000000)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨145, false, (34992459947/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (32756849233/62500000000)⟩, ⟨134, false, (436601/500000)⟩, ⟨345, false, (34974194801/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨128, false, (6482637257/7812500000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (109437/125000)⟩, ⟨18, false, (374349/500000)⟩, ⟨58, false, (109437/125000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (27205555051/50000000000)⟩, ⟨13, false, (20490741213/31250000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (63399/500000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (7411619961/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 23, 27, 28, 33, 38, 43, 44, 50, 51, 53, 54, 56, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 80, 81, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [37, 11, 71, 72, 29, 70, 16], ⟨346, true, (47917/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [38, 12, 72, 73, 43, 26], ⟨146, false, (568289/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [38, 66, 69, 6, 5, 2, 24], ⟨267, true, (1401/12500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [39, 67, 70, 7, 23, 62, 5], ⟨679, true, (136417/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [39, 65, 27, 8, 30, 66, 60], ⟨579, true, (47911/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,3, true⟩, [39, 60, 6, 72, 55, 53], ⟨37, false, (330767/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [40, 61, 7, 73, 30, 52], ⟨78, false, (13623/25000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [41, 62, 8, 74, 26, 87, 24], ⟨79, true, (178651/1000000)⟩⟩]
def state9 : List Endpoint := [⟨79, true, (178651/1000000)⟩, ⟨78, false, (13623/25000)⟩, ⟨37, false, (330767/500000)⟩, ⟨579, true, (47911/500000)⟩, ⟨679, true, (136417/1000000)⟩, ⟨267, true, (1401/12500)⟩, ⟨146, false, (568289/1000000)⟩, ⟨346, true, (47917/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [42, 63, 9, 75, 76, 22], ⟨157, true, (33451/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [7, 30, 69, 70, 38, 84, 12], ⟨237, true, (138017/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [8, 31, 70, 71, 80, 9], ⟨347, true, (103391/1000000)⟩⟩, ⟨.polynomial 59, [84, 48], ⟨249, true, (77567/200000)⟩⟩, ⟨.polynomial 60, [89, 20], ⟨58, true, (179131/250000)⟩⟩, ⟨.polynomial 61, [10, 73], ⟨124, true, (71193/100000)⟩⟩, ⟨.polynomial 62, [100, 91, 11], ⟨27, true, (1863/6250)⟩⟩, ⟨.polynomial 0, [98, 97, 14], ⟨34, true, (94417/250000)⟩⟩]
def state10 : List Endpoint := [⟨34, true, (94417/250000)⟩, ⟨27, true, (1863/6250)⟩, ⟨124, true, (71193/100000)⟩, ⟨58, true, (179131/250000)⟩, ⟨249, true, (77567/200000)⟩, ⟨347, true, (103391/1000000)⟩, ⟨237, true, (138017/1000000)⟩, ⟨157, true, (33451/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 63, [99, 93, 25], ⟨37, true, (313969/1000000)⟩⟩, ⟨.polynomial 64, [99, 93, 24], ⟨48, true, (336629/1000000)⟩⟩, ⟨.polynomial 65, [99, 10, 75], ⟨49, true, (364651/1000000)⟩⟩, ⟨.polynomial 66, [96, 95, 25], ⟨78, true, (30937/100000)⟩⟩, ⟨.polynomial 67, [23, 92, 86], ⟨123, true, (37763/125000)⟩⟩, ⟨.polynomial 68, [93, 92, 32], ⟨129, true, (6343/20000)⟩⟩, ⟨.polynomial 69, [11, 89, 86], ⟨345, true, (289391/1000000)⟩⟩, ⟨.polynomial 1, [90, 24, 78], ⟨358, true, (12739/40000)⟩⟩]
def state11 : List Endpoint := [⟨358, true, (12739/40000)⟩, ⟨345, true, (289391/1000000)⟩, ⟨129, true, (6343/20000)⟩, ⟨123, true, (37763/125000)⟩, ⟨78, true, (30937/100000)⟩, ⟨49, true, (364651/1000000)⟩, ⟨48, true, (336629/1000000)⟩, ⟨37, true, (313969/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 70, [88, 84, 32], ⟨456, true, (151337/500000)⟩⟩, ⟨.polynomial 71, [85, 82, 21], ⟨469, true, (322417/1000000)⟩⟩, ⟨.polynomial 72, [17, 81, 80], ⟨158, true, (79951/250000)⟩⟩, ⟨.polynomial 73, [54, 103, 14, 104, 20], ⟨56, true, (157669/1000000)⟩⟩, ⟨.polynomial 3, [7, 56, 102, 14, 66], ⟨234, true, (119387/1000000)⟩⟩, ⟨.polynomial 4, [0, 7, 8, 17, 71], ⟨239, true, (88771/500000)⟩⟩, ⟨.polynomial 5, [16, 101, 18, 102, 67], ⟨246, true, (179651/1000000)⟩⟩, ⟨.polynomial 6, [10, 7, 105, 99, 64], ⟨235, true, (99399/500000)⟩⟩]
def state12 : List Endpoint := [⟨235, true, (99399/500000)⟩, ⟨246, true, (179651/1000000)⟩, ⟨239, true, (88771/500000)⟩, ⟨234, true, (119387/1000000)⟩, ⟨56, true, (157669/1000000)⟩, ⟨158, true, (79951/250000)⟩, ⟨469, true, (322417/1000000)⟩, ⟨456, true, (151337/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 9, [18, 92, 1, 93, 30], ⟨247, true, (72953/500000)⟩⟩, ⟨.polynomial 10, [117, 88, 20, 100, 67], ⟨57, true, (13207/62500)⟩⟩, ⟨.polynomial 11, [21, 96, 114, 97, 81], ⟨589, true, (109109/1000000)⟩⟩, ⟨.polynomial 74, [47, 0, 22, 91, 65], ⟨59, true, (2433/25000)⟩⟩, ⟨.polynomial 12, [13, 92, 104, 98, 68], ⟨359, true, (4849/40000)⟩⟩, ⟨.polynomial 13, [105, 92, 104, 10, 71], ⟨157, true, (26979/200000)⟩⟩, ⟨.polynomial 14, [24, 94, 16, 103, 78], ⟨149, true, (31999/250000)⟩⟩, ⟨.polynomial 15, [52, 15, 26, 113, 78], ⟨38, true, (126589/1000000)⟩⟩]
def state13 : List Endpoint := [⟨38, true, (126589/1000000)⟩, ⟨149, true, (31999/250000)⟩, ⟨157, true, (26979/200000)⟩, ⟨359, true, (4849/40000)⟩, ⟨59, true, (2433/25000)⟩, ⟨589, true, (109109/1000000)⟩, ⟨57, true, (13207/62500)⟩, ⟨247, true, (72953/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨38, true, (126589/1000000)⟩, ⟨149, true, (31999/250000)⟩, ⟨157, true, (26979/200000)⟩, ⟨359, true, (4849/40000)⟩, ⟨59, true, (2433/25000)⟩, ⟨589, true, (109109/1000000)⟩, ⟨57, true, (13207/62500)⟩, ⟨247, true, (72953/500000)⟩, ⟨235, true, (99399/500000)⟩, ⟨246, true, (179651/1000000)⟩, ⟨239, true, (88771/500000)⟩, ⟨234, true, (119387/1000000)⟩, ⟨56, true, (157669/1000000)⟩, ⟨469, true, (322417/1000000)⟩, ⟨456, true, (151337/500000)⟩, ⟨358, true, (12739/40000)⟩, ⟨129, true, (6343/20000)⟩, ⟨123, true, (37763/125000)⟩, ⟨78, true, (30937/100000)⟩, ⟨49, true, (364651/1000000)⟩, ⟨48, true, (336629/1000000)⟩, ⟨37, true, (313969/1000000)⟩, ⟨34, true, (94417/250000)⟩, ⟨27, true, (1863/6250)⟩, ⟨124, true, (71193/100000)⟩, ⟨58, true, (179131/250000)⟩, ⟨249, true, (77567/200000)⟩, ⟨237, true, (138017/1000000)⟩, ⟨78, false, (13623/25000)⟩, ⟨37, false, (330767/500000)⟩, ⟨579, true, (47911/500000)⟩, ⟨267, true, (1401/12500)⟩, ⟨146, false, (568289/1000000)⟩, ⟨569, true, (19503/200000)⟩, ⟨236, true, (14513/125000)⟩, ⟨156, true, (84177/500000)⟩, ⟨356, true, (187979/1000000)⟩, ⟨28, true, (30533/250000)⟩, ⟨146, true, (331813/1000000)⟩, ⟨14, true, (76879/200000)⟩, ⟨369, true, (37527/250000)⟩, ⟨158, false, (51562444587/62500000000)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨145, false, (34992459947/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (32756849233/62500000000)⟩, ⟨134, false, (436601/500000)⟩, ⟨345, false, (34974194801/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨128, false, (6482637257/7812500000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (109437/125000)⟩, ⟨18, false, (374349/500000)⟩, ⟨58, false, (109437/125000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (20490741213/31250000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (7411619961/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 33, 34, 35, 37, 38, 42, 43, 45, 50, 53, 55, 58, 60, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 16, [26, 66, 16, 71, 42], ⟨259, true, (124007/1000000)⟩⟩, ⟨.polynomial 18, [81, 20, 80, 40, 17, 88, 64], ⟨169, true, (17963/125000)⟩⟩, ⟨.polynomial 19, [77, 22, 67, 24, 17, 88, 60], ⟨378, true, (139199/1000000)⟩⟩, ⟨.polynomial 20, [78, 22, 33, 25, 6, 89, 61], ⟨379, true, (23587/200000)⟩⟩, ⟨.polynomial 22, [37, 41, 83, 29, 3, 86, 59], ⟨256, true, (102889/1000000)⟩⟩, ⟨.polynomial 75, [92, 21, 18, 97, 24, 85, 58], ⟨69, true, (106953/1000000)⟩⟩, ⟨.polynomial 25, [21, 97, 31, 40, 6, 1, 66], ⟨268, true, (449/3125)⟩⟩, ⟨.polynomial 26, [32, 86, 12, 98, 11, 0, 62], ⟨256, true, (51837/500000)⟩⟩]
def state14 : List Endpoint := [⟨256, true, (51837/500000)⟩, ⟨268, true, (449/3125)⟩, ⟨69, true, (106953/1000000)⟩, ⟨256, true, (102889/1000000)⟩, ⟨379, true, (23587/200000)⟩, ⟨378, true, (139199/1000000)⟩, ⟨169, true, (17963/125000)⟩, ⟨259, true, (124007/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 27, [23, 98, 33, 18, 8, 7, 68], ⟨289, true, (52927/200000)⟩⟩, ⟨.polynomial 28, [96, 0, 91, 35, 29, 88, 70], ⟨468, true, (166209/1000000)⟩⟩, ⟨.polynomial 31, [49, 85, 80, 99, 96, 86, 57], ⟨17, true, (215911/1000000)⟩⟩, ⟨.polynomial 32, [49, 86, 80, 87, 81, 47, 58], ⟨167, true, (7979/50000)⟩⟩, ⟨.polynomial 34, [23, 14, 36, 87, 29, 85, 58], ⟨257, true, (63221/500000)⟩⟩, ⟨.polynomial 76, [35, 78, 99, 28, 34, 85, 70], ⟨347, true, (107299/1000000)⟩⟩, ⟨.polynomial 35, [29, 99, 39, 88, 14, 49, 74], ⟨168, true, (839/6250)⟩⟩, ⟨.polynomial 77, [30, 9, 40, 55, 15, 48, 75], ⟨689, true, (175797/1000000)⟩⟩]
def state15 : List Endpoint := [⟨689, true, (175797/1000000)⟩, ⟨168, true, (839/6250)⟩, ⟨347, true, (107299/1000000)⟩, ⟨257, true, (63221/500000)⟩, ⟨167, true, (7979/50000)⟩, ⟨17, true, (215911/1000000)⟩, ⟨468, true, (166209/1000000)⟩, ⟨289, true, (52927/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 38, [27, 14, 94, 95, 33, 29, 69], ⟨369, true, (178069/1000000)⟩⟩, ⟨.polynomial 78, [108, 11, 96], ⟨29, true, (292953/1000000)⟩⟩, ⟨.polynomial 43, [106, 12, 1], ⟨39, true, (189011/500000)⟩⟩, ⟨.polynomial 44, [105, 8, 89], ⟨14, true, (401911/1000000)⟩⟩, ⟨.polynomial 45, [107, 102, 10], ⟨48, true, (352209/1000000)⟩⟩, ⟨.polynomial 48, [103, 15, 5], ⟨89, true, (1503/4000)⟩⟩, ⟨.polynomial 79, [14, 102, 57], ⟨125, true, (91257/250000)⟩⟩, ⟨.polynomial 80, [103, 54, 11], ⟨127, true, (18233/50000)⟩⟩]
def state16 : List Endpoint := [⟨127, true, (18233/50000)⟩, ⟨125, true, (91257/250000)⟩, ⟨89, true, (1503/4000)⟩, ⟨48, true, (352209/1000000)⟩, ⟨14, true, (401911/1000000)⟩, ⟨39, true, (189011/500000)⟩, ⟨29, true, (292953/1000000)⟩, ⟨369, true, (178069/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 51, [104, 103, 22], ⟨129, true, (41213/125000)⟩⟩, ⟨.polynomial 81, [11, 100, 98], ⟨345, true, (293299/1000000)⟩⟩, ⟨.polynomial 52, [12, 22, 93], ⟨349, true, (159117/500000)⟩⟩, ⟨.polynomial 53, [102, 24, 92], ⟨358, true, (325199/1000000)⟩⟩, ⟨.polynomial 54, [98, 97, 16], ⟨146, true, (17279/50000)⟩⟩, ⟨.polynomial 55, [31, 94, 93], ⟨158, true, (64179/200000)⟩⟩, ⟨.polynomial 82, [9, 93], ⟨248, true, (14331/125000)⟩⟩, ⟨.polynomial 56, [54, 59], ⟨28, true, (69651/500000)⟩⟩]
def state17 : List Endpoint := [⟨28, true, (69651/500000)⟩, ⟨248, true, (14331/125000)⟩, ⟨158, true, (64179/200000)⟩, ⟨146, true, (17279/50000)⟩, ⟨358, true, (325199/1000000)⟩, ⟨349, true, (159117/500000)⟩, ⟨345, true, (293299/1000000)⟩, ⟨129, true, (41213/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 57, [12, 90], ⟨15, true, (130827/1000000)⟩⟩, ⟨.polynomial 83, [47, 65], ⟨145, true, (67267/500000)⟩⟩, ⟨.polynomial 84, [0], ⟨134, false, (432733/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [97, 27, 47, 126, 119, 10, 101], ⟨169, true, (9193/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [97, 115, 30, 127, 125, 44, 39], ⟨356, true, (97777/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [98, 116, 31, 128, 58, 64, 33], ⟨367, true, (154757/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [99, 117, 32, 129, 44, 25, 68], ⟨567, true, (60573/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [98, 113, 124, 127, 57, 36, 103], ⟨678, true, (407/3125)⟩⟩]
def state18 : List Endpoint := [⟨678, true, (407/3125)⟩, ⟨567, true, (60573/500000)⟩, ⟨367, true, (154757/1000000)⟩, ⟨356, true, (97777/500000)⟩, ⟨169, true, (9193/62500)⟩, ⟨134, false, (432733/500000)⟩, ⟨145, true, (67267/500000)⟩, ⟨15, true, (130827/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨678, true, (407/3125)⟩, ⟨567, true, (60573/500000)⟩, ⟨367, true, (154757/1000000)⟩, ⟨356, true, (97777/500000)⟩, ⟨169, true, (9193/62500)⟩, ⟨134, false, (432733/500000)⟩, ⟨145, true, (67267/500000)⟩, ⟨15, true, (130827/1000000)⟩, ⟨28, true, (69651/500000)⟩, ⟨248, true, (14331/125000)⟩, ⟨158, true, (64179/200000)⟩, ⟨146, true, (17279/50000)⟩, ⟨358, true, (325199/1000000)⟩, ⟨349, true, (159117/500000)⟩, ⟨345, true, (293299/1000000)⟩, ⟨127, true, (18233/50000)⟩, ⟨125, true, (91257/250000)⟩, ⟨89, true, (1503/4000)⟩, ⟨48, true, (352209/1000000)⟩, ⟨14, true, (401911/1000000)⟩, ⟨39, true, (189011/500000)⟩, ⟨29, true, (292953/1000000)⟩, ⟨369, true, (178069/1000000)⟩, ⟨168, true, (839/6250)⟩, ⟨347, true, (107299/1000000)⟩, ⟨257, true, (63221/500000)⟩, ⟨167, true, (7979/50000)⟩, ⟨256, true, (51837/500000)⟩, ⟨259, true, (124007/1000000)⟩, ⟨38, true, (126589/1000000)⟩, ⟨149, true, (31999/250000)⟩, ⟨157, true, (26979/200000)⟩, ⟨59, true, (2433/25000)⟩, ⟨247, true, (72953/500000)⟩, ⟨246, true, (179651/1000000)⟩, ⟨239, true, (88771/500000)⟩, ⟨234, true, (119387/1000000)⟩, ⟨469, true, (322417/1000000)⟩, ⟨123, true, (37763/125000)⟩, ⟨124, true, (71193/100000)⟩, ⟨249, true, (77567/200000)⟩, ⟨37, false, (330767/500000)⟩, ⟨158, false, (51562444587/62500000000)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨145, false, (34992459947/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (32756849233/62500000000)⟩, ⟨345, false, (34974194801/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨128, false, (6482637257/7812500000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (109437/125000)⟩, ⟨18, false, (374349/500000)⟩, ⟨58, false, (109437/125000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (20490741213/31250000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (7411619961/15625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 32, 39, 40, 41, 42, 44, 47, 49, 50, 51, 53, 57, 64, 66, 69, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127, 128, 129, 131, 132, 133] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [41, 2, 82, 86, 7, 75, 31], ⟨156, true, (174921/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [57, 24, 82, 84, 91, 39, 81], ⟨236, true, (118973/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [56, 74, 27, 35, 82, 78, 14], ⟨378, true, (1421/10000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [56, 14, 82, 37, 31, 73, 68], ⟨569, true, (105271/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [57, 73, 19, 37, 32, 74, 69], ⟨579, true, (48151/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [53, 9, 83, 84, 41, 82, 18], ⟨346, true, (102131/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [54, 10, 84, 85, 59, 36], ⟨146, false, (567011/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [54, 79, 81, 31, 45, 46, 23], ⟨127, true, (9557/25000)⟩⟩]
def state19 : List Endpoint := [⟨127, true, (9557/25000)⟩, ⟨146, false, (567011/1000000)⟩, ⟨346, true, (102131/500000)⟩, ⟨579, true, (48151/500000)⟩, ⟨569, true, (105271/1000000)⟩, ⟨378, true, (1421/10000)⟩, ⟨236, true, (118973/1000000)⟩, ⟨156, true, (174921/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [55, 80, 82, 32, 6, 42, 35], ⟨267, true, (118843/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [56, 81, 83, 33, 44, 49, 37], ⟨279, true, (707/4000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [57, 82, 84, 34, 32, 47, 6], ⟨679, true, (153457/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [57, 75, 8, 85, 40, 68], ⟨78, false, (542331/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [58, 76, 9, 86, 32, 44, 29], ⟨79, true, (98267/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [59, 77, 10, 87, 88, 23], ⟨157, true, (135089/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [7, 40, 82, 83, 50, 52, 12], ⟨237, true, (74563/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [8, 41, 83, 84, 54, 49], ⟨247, true, (29247/200000)⟩⟩]
def state20 : List Endpoint := [⟨247, true, (29247/200000)⟩, ⟨237, true, (74563/500000)⟩, ⟨157, true, (135089/1000000)⟩, ⟨79, true, (98267/500000)⟩, ⟨78, false, (542331/1000000)⟩, ⟨679, true, (153457/1000000)⟩, ⟨279, true, (707/4000)⟩, ⟨267, true, (118843/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 60, [98, 17], ⟨58, true, (180249/250000)⟩⟩, ⟨.polynomial 61, [8, 85], ⟨124, true, (718693/1000000)⟩⟩, ⟨.polynomial 62, [106, 100, 9], ⟨27, true, (304843/1000000)⟩⟩, ⟨.polynomial 0, [105, 104, 13], ⟨34, true, (195131/500000)⟩⟩, ⟨.polynomial 63, [106, 102, 22], ⟨37, true, (340757/1000000)⟩⟩, ⟨.polynomial 65, [105, 8, 87], ⟨49, true, (191267/500000)⟩⟩, ⟨.polynomial 66, [104, 103, 22], ⟨78, true, (3953/12500)⟩⟩, ⟨.polynomial 67, [21, 102, 96], ⟨123, true, (304973/1000000)⟩⟩]
def state21 : List Endpoint := [⟨123, true, (304973/1000000)⟩, ⟨78, true, (3953/12500)⟩, ⟨49, true, (191267/500000)⟩, ⟨37, true, (340757/1000000)⟩, ⟨34, true, (195131/500000)⟩, ⟨27, true, (304843/1000000)⟩, ⟨124, true, (718693/1000000)⟩, ⟨58, true, (180249/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 85, [8, 14, 90], ⟨249, true, (83197/200000)⟩⟩, ⟨.polynomial 68, [104, 103, 29], ⟨129, true, (10409/31250)⟩⟩, ⟨.polynomial 1, [100, 23, 90], ⟨358, true, (3281/10000)⟩⟩, ⟨.polynomial 70, [99, 95, 28], ⟨456, true, (153573/500000)⟩⟩, ⟨.polynomial 71, [96, 94, 17], ⟨469, true, (339457/1000000)⟩⟩, ⟨.polynomial 72, [15, 93, 92], ⟨158, true, (321089/1000000)⟩⟩, ⟨.polynomial 3, [6, 39, 110, 12, 79], ⟨234, true, (122687/1000000)⟩⟩, ⟨.polynomial 4, [0, 5, 7, 6, 84], ⟨239, true, (38417/200000)⟩⟩]
def state22 : List Endpoint := [⟨239, true, (38417/200000)⟩, ⟨234, true, (122687/1000000)⟩, ⟨158, true, (321089/1000000)⟩, ⟨469, true, (339457/1000000)⟩, ⟨456, true, (153573/500000)⟩, ⟨358, true, (3281/10000)⟩, ⟨129, true, (10409/31250)⟩, ⟨249, true, (83197/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨239, true, (38417/200000)⟩, ⟨234, true, (122687/1000000)⟩, ⟨158, true, (321089/1000000)⟩, ⟨469, true, (339457/1000000)⟩, ⟨456, true, (153573/500000)⟩, ⟨358, true, (3281/10000)⟩, ⟨129, true, (10409/31250)⟩, ⟨249, true, (83197/200000)⟩, ⟨123, true, (304973/1000000)⟩, ⟨78, true, (3953/12500)⟩, ⟨49, true, (191267/500000)⟩, ⟨37, true, (340757/1000000)⟩, ⟨34, true, (195131/500000)⟩, ⟨27, true, (304843/1000000)⟩, ⟨124, true, (718693/1000000)⟩, ⟨58, true, (180249/250000)⟩, ⟨237, true, (74563/500000)⟩, ⟨78, false, (542331/1000000)⟩, ⟨279, true, (707/4000)⟩, ⟨127, true, (9557/25000)⟩, ⟨146, false, (567011/1000000)⟩, ⟨579, true, (48151/500000)⟩, ⟨569, true, (105271/1000000)⟩, ⟨156, true, (174921/1000000)⟩, ⟨356, true, (97777/500000)⟩, ⟨134, false, (432733/500000)⟩, ⟨145, true, (67267/500000)⟩, ⟨15, true, (130827/1000000)⟩, ⟨28, true, (69651/500000)⟩, ⟨146, true, (17279/50000)⟩, ⟨345, true, (293299/1000000)⟩, ⟨48, true, (352209/1000000)⟩, ⟨14, true, (401911/1000000)⟩, ⟨29, true, (292953/1000000)⟩, ⟨369, true, (178069/1000000)⟩, ⟨59, true, (2433/25000)⟩, ⟨37, false, (330767/500000)⟩, ⟨158, false, (51562444587/62500000000)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨145, false, (34992459947/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (32756849233/62500000000)⟩, ⟨345, false, (34974194801/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨128, false, (6482637257/7812500000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨89, false, (109437/125000)⟩, ⟨18, false, (374349/500000)⟩, ⟨58, false, (109437/125000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (20490741213/31250000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (7411619961/15625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 22, 24, 25, 27, 28, 31, 35, 37, 38, 39, 40, 43, 46, 50, 51, 53, 54, 64, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 5, [14, 72, 7, 73, 43], ⟨246, true, (92677/500000)⟩⟩, ⟨.polynomial 6, [9, 6, 75, 70, 41], ⟨235, true, (25547/125000)⟩⟩, ⟨.polynomial 9, [16, 64, 1, 65, 22], ⟨247, true, (148279/1000000)⟩⟩, ⟨.polynomial 10, [84, 61, 18, 71, 44], ⟨57, true, (42421/200000)⟩⟩, ⟨.polynomial 11, [19, 68, 39, 69, 56], ⟨589, true, (55147/500000)⟩⟩, ⟨.polynomial 74, [32, 0, 20, 64, 42], ⟨59, true, (49383/500000)⟩⟩, ⟨.polynomial 12, [36, 65, 75, 70, 45], ⟨359, true, (60937/500000)⟩⟩, ⟨.polynomial 13, [76, 65, 75, 9, 48], ⟨157, true, (135123/1000000)⟩⟩]
def state23 : List Endpoint := [⟨157, true, (135123/1000000)⟩, ⟨359, true, (60937/500000)⟩, ⟨59, true, (49383/500000)⟩, ⟨589, true, (55147/500000)⟩, ⟨57, true, (42421/200000)⟩, ⟨247, true, (148279/1000000)⟩, ⟨235, true, (25547/125000)⟩, ⟨246, true, (92677/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 14, [22, 67, 14, 34, 54], ⟨149, true, (67141/500000)⟩⟩, ⟨.polynomial 15, [37, 14, 24, 83, 54], ⟨38, true, (27051/200000)⟩⟩, ⟨.polynomial 16, [17, 69, 16, 74, 48], ⟨259, true, (65881/500000)⟩⟩, ⟨.polynomial 18, [84, 21, 83, 43, 17, 90, 67], ⟨169, true, (4707/31250)⟩⟩, ⟨.polynomial 19, [80, 43, 70, 24, 17, 90, 64], ⟨378, true, (72147/500000)⟩⟩, ⟨.polynomial 20, [81, 23, 34, 25, 6, 91, 65], ⟨379, true, (122453/1000000)⟩⟩, ⟨.polynomial 22, [36, 42, 86, 29, 3, 89, 63], ⟨256, true, (53667/500000)⟩⟩, ⟨.polynomial 75, [94, 21, 18, 98, 25, 88, 63], ⟨69, true, (11237/100000)⟩⟩]
def state24 : List Endpoint := [⟨69, true, (11237/100000)⟩, ⟨256, true, (53667/500000)⟩, ⟨379, true, (122453/1000000)⟩, ⟨378, true, (72147/500000)⟩, ⟨169, true, (4707/31250)⟩, ⟨259, true, (65881/500000)⟩, ⟨38, true, (27051/200000)⟩, ⟨149, true, (67141/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 27, [21, 49, 31, 16, 6, 5, 70], ⟨289, true, (36029/125000)⟩⟩, ⟨.polynomial 28, [96, 0, 92, 24, 48, 89, 72], ⟨468, true, (177523/1000000)⟩⟩, ⟨.polynomial 29, [94, 1, 27, 90, 93, 36, 73], ⟨678, true, (131277/1000000)⟩⟩, ⟨.polynomial 31, [51, 87, 82, 100, 97, 88, 61], ⟨17, true, (109411/500000)⟩⟩, ⟨.polynomial 32, [49, 88, 82, 89, 83, 44, 62], ⟨167, true, (163127/1000000)⟩⟩, ⟨.polynomial 34, [22, 13, 35, 89, 29, 87, 46], ⟨257, true, (64577/500000)⟩⟩, ⟨.polynomial 86, [36, 43, 13, 0, 28, 88, 69], ⟨157, true, (135853/1000000)⟩⟩, ⟨.polynomial 76, [35, 81, 101, 28, 34, 88, 74], ⟨347, true, (22501/200000)⟩⟩]
def state25 : List Endpoint := [⟨347, true, (22501/200000)⟩, ⟨157, true, (135853/1000000)⟩, ⟨257, true, (64577/500000)⟩, ⟨167, true, (163127/1000000)⟩, ⟨17, true, (109411/500000)⟩, ⟨678, true, (131277/1000000)⟩, ⟨468, true, (177523/1000000)⟩, ⟨289, true, (36029/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 35, [29, 101, 39, 91, 14, 47, 78], ⟨168, true, (138417/1000000)⟩⟩, ⟨.polynomial 77, [30, 9, 40, 59, 15, 47, 79], ⟨689, true, (4099/20000)⟩⟩, ⟨.polynomial 38, [27, 14, 97, 98, 34, 29, 74], ⟨369, true, (46649/250000)⟩⟩, ⟨.polynomial 78, [109, 11, 99], ⟨29, true, (29837/100000)⟩⟩, ⟨.polynomial 43, [108, 12, 1], ⟨39, true, (195983/500000)⟩⟩, ⟨.polynomial 44, [107, 9, 92], ⟨14, true, (202411/500000)⟩⟩, ⟨.polynomial 45, [109, 105, 12], ⟨48, true, (363523/1000000)⟩⟩, ⟨.polynomial 87, [108, 106, 6], ⟨18, true, (324417/1000000)⟩⟩]
def state26 : List Endpoint := [⟨18, true, (324417/1000000)⟩, ⟨48, true, (363523/1000000)⟩, ⟨14, true, (202411/500000)⟩, ⟨39, true, (195983/500000)⟩, ⟨29, true, (29837/100000)⟩, ⟨369, true, (46649/250000)⟩, ⟨689, true, (4099/20000)⟩, ⟨168, true, (138417/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 47, [108, 107, 13], ⟨78, true, (317277/1000000)⟩⟩, ⟨.polynomial 48, [108, 17, 7], ⟨89, true, (5129/12500)⟩⟩, ⟨.polynomial 50, [31, 52, 94], ⟨249, true, (418029/1000000)⟩⟩, ⟨.polynomial 79, [20, 108, 58], ⟨125, true, (75051/200000)⟩⟩, ⟨.polynomial 51, [109, 108, 24], ⟨129, true, (21039/62500)⟩⟩, ⟨.polynomial 81, [13, 105, 103], ⟨345, true, (59701/200000)⟩⟩, ⟨.polynomial 52, [14, 24, 98], ⟨349, true, (163979/500000)⟩⟩, ⟨.polynomial 53, [107, 26, 97], ⟨358, true, (165147/500000)⟩⟩]
def state27 : List Endpoint := [⟨358, true, (165147/500000)⟩, ⟨349, true, (163979/500000)⟩, ⟨345, true, (59701/200000)⟩, ⟨129, true, (21039/62500)⟩, ⟨125, true, (75051/200000)⟩, ⟨249, true, (418029/1000000)⟩, ⟨89, true, (5129/12500)⟩, ⟨78, true, (317277/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 54, [103, 102, 19], ⟨146, true, (349127/1000000)⟩⟩, ⟨.polynomial 82, [10, 97], ⟨248, true, (118331/1000000)⟩⟩, ⟨.polynomial 56, [55, 59], ⟨28, true, (71617/500000)⟩⟩, ⟨.polynomial 57, [13, 95], ⟨15, true, (65887/500000)⟩⟩, ⟨.polynomial 83, [48, 64], ⟨145, true, (68453/500000)⟩⟩, ⟨.polynomial 84, [0], ⟨134, false, (431547/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [101, 118, 30, 128, 127, 44, 39], ⟨356, true, (98927/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [102, 119, 31, 129, 58, 63, 33], ⟨367, true, (20569/125000)⟩⟩]
def state28 : List Endpoint := [⟨367, true, (20569/125000)⟩, ⟨356, true, (98927/500000)⟩, ⟨134, false, (431547/500000)⟩, ⟨145, true, (68453/500000)⟩, ⟨15, true, (65887/500000)⟩, ⟨28, true, (71617/500000)⟩, ⟨248, true, (118331/1000000)⟩, ⟨146, true, (349127/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨367, true, (20569/125000)⟩, ⟨356, true, (98927/500000)⟩, ⟨134, false, (431547/500000)⟩, ⟨145, true, (68453/500000)⟩, ⟨15, true, (65887/500000)⟩, ⟨28, true, (71617/500000)⟩, ⟨248, true, (118331/1000000)⟩, ⟨146, true, (349127/1000000)⟩, ⟨358, true, (165147/500000)⟩, ⟨349, true, (163979/500000)⟩, ⟨345, true, (59701/200000)⟩, ⟨129, true, (21039/62500)⟩, ⟨125, true, (75051/200000)⟩, ⟨249, true, (418029/1000000)⟩, ⟨89, true, (5129/12500)⟩, ⟨78, true, (317277/1000000)⟩, ⟨18, true, (324417/1000000)⟩, ⟨48, true, (363523/1000000)⟩, ⟨14, true, (202411/500000)⟩, ⟨39, true, (195983/500000)⟩, ⟨29, true, (29837/100000)⟩, ⟨369, true, (46649/250000)⟩, ⟨168, true, (138417/1000000)⟩, ⟨347, true, (22501/200000)⟩, ⟨157, true, (135853/1000000)⟩, ⟨257, true, (64577/500000)⟩, ⟨167, true, (163127/1000000)⟩, ⟨17, true, (109411/500000)⟩, ⟨69, true, (11237/100000)⟩, ⟨256, true, (53667/500000)⟩, ⟨378, true, (72147/500000)⟩, ⟨169, true, (4707/31250)⟩, ⟨259, true, (65881/500000)⟩, ⟨38, true, (27051/200000)⟩, ⟨149, true, (67141/500000)⟩, ⟨59, true, (49383/500000)⟩, ⟨57, true, (42421/200000)⟩, ⟨247, true, (148279/1000000)⟩, ⟨246, true, (92677/500000)⟩, ⟨239, true, (38417/200000)⟩, ⟨234, true, (122687/1000000)⟩, ⟨469, true, (339457/1000000)⟩, ⟨123, true, (304973/1000000)⟩, ⟨124, true, (718693/1000000)⟩, ⟨78, false, (542331/1000000)⟩, ⟨127, true, (9557/25000)⟩, ⟨579, true, (48151/500000)⟩, ⟨37, false, (330767/500000)⟩, ⟨158, false, (51562444587/62500000000)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨145, false, (34992459947/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (32756849233/62500000000)⟩, ⟨345, false, (34974194801/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨128, false, (6482637257/7812500000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨89, false, (109437/125000)⟩, ⟨18, false, (374349/500000)⟩, ⟨58, false, (109437/125000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (20490741213/31250000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (7411619961/15625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 32, 33, 35, 36, 37, 38, 39, 42, 44, 45, 47, 48, 49, 51, 56, 62, 65, 67, 69, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [66, 83, 28, 93, 36, 25, 46], ⟨567, true, (1913/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [65, 79, 89, 92, 16, 31, 69], ⟨678, true, (33021/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [49, 2, 89, 93, 6, 82, 26], ⟨156, true, (21967/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [64, 25, 89, 91, 98, 45, 88], ⟨236, true, (11933/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,1, true⟩, [48, 2, 90, 91, 31, 20], ⟨16, true, (18631/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [64, 12, 89, 43, 37, 80, 75], ⟨569, true, (108497/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [65, 80, 51, 43, 38, 81, 76], ⟨579, true, (12141/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [61, 38, 90, 91, 50, 20], ⟨246, true, (23211/125000)⟩⟩]
def state29 : List Endpoint := [⟨246, true, (23211/125000)⟩, ⟨579, true, (12141/125000)⟩, ⟨569, true, (108497/1000000)⟩, ⟨16, true, (18631/200000)⟩, ⟨236, true, (11933/100000)⟩, ⟨156, true, (21967/125000)⟩, ⟨678, true, (33021/250000)⟩, ⟨567, true, (1913/15625)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [62, 39, 91, 92, 48, 90, 17], ⟨346, true, (208073/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [63, 40, 92, 93, 68, 43], ⟨146, false, (17687/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [63, 87, 89, 33, 52, 53, 22], ⟨127, true, (19393/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [64, 88, 90, 34, 7, 3, 40], ⟨267, true, (122349/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [65, 89, 91, 35, 51, 25, 44], ⟨279, true, (189363/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [66, 90, 92, 36, 34, 54, 7], ⟨679, true, (7993/50000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [66, 83, 44, 93, 47, 76], ⟨78, false, (270397/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [67, 84, 45, 94, 34, 50, 29], ⟨79, true, (8243/40000)⟩⟩]
def state30 : List Endpoint := [⟨79, true, (8243/40000)⟩, ⟨78, false, (270397/500000)⟩, ⟨679, true, (7993/50000)⟩, ⟨279, true, (189363/1000000)⟩, ⟨267, true, (122349/1000000)⟩, ⟨127, true, (19393/50000)⟩, ⟨146, false, (17687/31250)⟩, ⟨346, true, (208073/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [6, 42, 89, 90, 56, 58, 12], ⟨237, true, (150801/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [7, 43, 90, 91, 60, 9], ⟨247, true, (148603/1000000)⟩⟩, ⟨.polynomial 60, [105, 17], ⟨58, true, (361141/500000)⟩⟩, ⟨.polynomial 61, [7, 92], ⟨124, true, (722199/1000000)⟩⟩, ⟨.polynomial 62, [113, 107, 8], ⟨27, true, (308349/1000000)⟩⟩, ⟨.polynomial 0, [112, 111, 12], ⟨34, true, (394073/1000000)⟩⟩, ⟨.polynomial 63, [113, 109, 22], ⟨37, true, (43819/125000)⟩⟩, ⟨.polynomial 65, [112, 7, 94], ⟨49, true, (15683/40000)⟩⟩]
def state31 : List Endpoint := [⟨49, true, (15683/40000)⟩, ⟨37, true, (43819/125000)⟩, ⟨34, true, (394073/1000000)⟩, ⟨27, true, (308349/1000000)⟩, ⟨124, true, (722199/1000000)⟩, ⟨58, true, (361141/500000)⟩, ⟨247, true, (148603/1000000)⟩, ⟨237, true, (150801/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨49, true, (15683/40000)⟩, ⟨37, true, (43819/125000)⟩, ⟨34, true, (394073/1000000)⟩, ⟨27, true, (308349/1000000)⟩, ⟨124, true, (722199/1000000)⟩, ⟨58, true, (361141/500000)⟩, ⟨247, true, (148603/1000000)⟩, ⟨237, true, (150801/1000000)⟩, ⟨78, false, (270397/500000)⟩, ⟨679, true, (7993/50000)⟩, ⟨279, true, (189363/1000000)⟩, ⟨127, true, (19393/50000)⟩, ⟨146, false, (17687/31250)⟩, ⟨579, true, (12141/125000)⟩, ⟨569, true, (108497/1000000)⟩, ⟨16, true, (18631/200000)⟩, ⟨236, true, (11933/100000)⟩, ⟨156, true, (21967/125000)⟩, ⟨678, true, (33021/250000)⟩, ⟨567, true, (1913/15625)⟩, ⟨356, true, (98927/500000)⟩, ⟨134, false, (431547/500000)⟩, ⟨145, true, (68453/500000)⟩, ⟨15, true, (65887/500000)⟩, ⟨28, true, (71617/500000)⟩, ⟨248, true, (118331/1000000)⟩, ⟨146, true, (349127/1000000)⟩, ⟨358, true, (165147/500000)⟩, ⟨345, true, (59701/200000)⟩, ⟨129, true, (21039/62500)⟩, ⟨48, true, (363523/1000000)⟩, ⟨14, true, (202411/500000)⟩, ⟨29, true, (29837/100000)⟩, ⟨369, true, (46649/250000)⟩, ⟨168, true, (138417/1000000)⟩, ⟨157, true, (135853/1000000)⟩, ⟨17, true, (109411/500000)⟩, ⟨59, true, (49383/500000)⟩, ⟨37, false, (330767/500000)⟩, ⟨158, false, (51562444587/62500000000)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨145, false, (34992459947/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (32756849233/62500000000)⟩, ⟨345, false, (34974194801/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨128, false, (6482637257/7812500000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨89, false, (109437/125000)⟩, ⟨18, false, (374349/500000)⟩, ⟨58, false, (109437/125000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (7411619961/15625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 41, 42, 44, 45, 46, 48, 51, 59, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 88, [15, 75, 34], ⟨18, true, (81143/250000)⟩⟩, ⟨.polynomial 66, [77, 76, 19], ⟨78, true, (79521/250000)⟩⟩, ⟨.polynomial 67, [18, 75, 69], ⟨123, true, (30533/100000)⟩⟩, ⟨.polynomial 85, [9, 13, 63], ⟨249, true, (215483/500000)⟩⟩, ⟨.polynomial 70, [70, 66, 23], ⟨456, true, (19277/62500)⟩⟩, ⟨.polynomial 71, [67, 65, 14], ⟨469, true, (17293/50000)⟩⟩, ⟨.polynomial 89, [42, 81, 5, 82, 14], ⟨16, true, (93447/1000000)⟩⟩, ⟨.polynomial 3, [4, 32, 81, 11, 53], ⟨234, true, (31121/250000)⟩⟩]
def state32 : List Endpoint := [⟨234, true, (31121/250000)⟩, ⟨16, true, (93447/1000000)⟩, ⟨469, true, (17293/50000)⟩, ⟨456, true, (19277/62500)⟩, ⟨249, true, (215483/500000)⟩, ⟨123, true, (30533/100000)⟩, ⟨78, true, (79521/250000)⟩, ⟨18, true, (81143/250000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 4, [0, 37, 5, 4, 58], ⟨239, true, (198683/1000000)⟩⟩, ⟨.polynomial 5, [13, 81, 5, 82, 54], ⟨246, true, (94187/500000)⟩⟩, ⟨.polynomial 6, [7, 37, 84, 79, 52], ⟨235, true, (205517/1000000)⟩⟩, ⟨.polynomial 9, [15, 73, 1, 74, 23], ⟨247, true, (149621/1000000)⟩⟩, ⟨.polynomial 10, [92, 70, 17, 80, 55], ⟨57, true, (212333/1000000)⟩⟩, ⟨.polynomial 11, [18, 77, 50, 78, 67], ⟨589, true, (55331/500000)⟩⟩, ⟨.polynomial 74, [37, 0, 19, 73, 53], ⟨59, true, (12387/125000)⟩⟩, ⟨.polynomial 12, [43, 74, 84, 79, 56], ⟨359, true, (122739/1000000)⟩⟩]
def state33 : List Endpoint := [⟨359, true, (122739/1000000)⟩, ⟨59, true, (12387/125000)⟩, ⟨589, true, (55331/500000)⟩, ⟨57, true, (212333/1000000)⟩, ⟨247, true, (149621/1000000)⟩, ⟨235, true, (205517/1000000)⟩, ⟨246, true, (94187/500000)⟩, ⟨239, true, (198683/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 14, [20, 75, 45, 38, 64], ⟨149, true, (68103/500000)⟩⟩, ⟨.polynomial 15, [41, 44, 22, 91, 64], ⟨38, true, (137323/1000000)⟩⟩, ⟨.polynomial 16, [14, 77, 47, 82, 58], ⟨259, true, (135019/1000000)⟩⟩, ⟨.polynomial 18, [92, 19, 91, 50, 48, 97, 76], ⟨169, true, (76389/500000)⟩⟩, ⟨.polynomial 19, [88, 50, 78, 22, 47, 97, 74], ⟨378, true, (36657/250000)⟩⟩, ⟨.polynomial 20, [89, 21, 34, 23, 5, 98, 75], ⟨379, true, (124859/1000000)⟩⟩, ⟨.polynomial 22, [36, 46, 94, 27, 3, 97, 73], ⟨256, true, (108817/1000000)⟩⟩, ⟨.polynomial 75, [101, 52, 17, 105, 23, 96, 73], ⟨69, true, (22889/200000)⟩⟩]
def state34 : List Endpoint := [⟨69, true, (22889/200000)⟩, ⟨256, true, (108817/1000000)⟩, ⟨379, true, (124859/1000000)⟩, ⟨378, true, (36657/250000)⟩, ⟨169, true, (76389/500000)⟩, ⟨259, true, (135019/1000000)⟩, ⟨38, true, (137323/1000000)⟩, ⟨149, true, (68103/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 27, [51, 56, 29, 15, 6, 5, 79], ⟨289, true, (148777/500000)⟩⟩, ⟨.polynomial 28, [103, 0, 100, 21, 55, 97, 81], ⟨468, true, (45877/250000)⟩⟩, ⟨.polynomial 29, [102, 1, 24, 98, 101, 36, 82], ⟨678, true, (135273/1000000)⟩⟩, ⟨.polynomial 31, [58, 95, 90, 107, 104, 96, 71], ⟨17, true, (43861/200000)⟩⟩, ⟨.polynomial 32, [54, 96, 90, 97, 91, 48, 72], ⟨167, true, (82049/500000)⟩⟩, ⟨.polynomial 34, [21, 64, 33, 97, 26, 95, 50], ⟨257, true, (16289/125000)⟩⟩, ⟨.polynomial 86, [34, 43, 13, 0, 59, 96, 79], ⟨157, true, (68891/500000)⟩⟩, ⟨.polynomial 76, [33, 89, 108, 58, 32, 96, 84], ⟨347, true, (114183/1000000)⟩⟩]
def state35 : List Endpoint := [⟨347, true, (114183/1000000)⟩, ⟨157, true, (68891/500000)⟩, ⟨257, true, (16289/125000)⟩, ⟨167, true, (82049/500000)⟩, ⟨17, true, (43861/200000)⟩, ⟨678, true, (135273/1000000)⟩, ⟨468, true, (45877/250000)⟩, ⟨289, true, (148777/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 35, [59, 25, 37, 99, 14, 49, 87], ⟨168, true, (17437/125000)⟩⟩, ⟨.polynomial 77, [60, 9, 38, 66, 15, 47, 88], ⟨689, true, (107031/500000)⟩⟩, ⟨.polynomial 38, [26, 14, 105, 106, 31, 28, 84], ⟨369, true, (18959/100000)⟩⟩, ⟨.polynomial 78, [116, 11, 107], ⟨29, true, (60089/200000)⟩⟩, ⟨.polynomial 43, [115, 12, 1], ⟨39, true, (79407/200000)⟩⟩, ⟨.polynomial 44, [114, 9, 100], ⟨14, true, (81061/200000)⟩⟩, ⟨.polynomial 45, [116, 113, 12], ⟨48, true, (92377/250000)⟩⟩, ⟨.polynomial 87, [32, 114, 6], ⟨18, true, (325943/1000000)⟩⟩]
def state36 : List Endpoint := [⟨18, true, (325943/1000000)⟩, ⟨48, true, (92377/250000)⟩, ⟨14, true, (81061/200000)⟩, ⟨39, true, (79407/200000)⟩, ⟨29, true, (60089/200000)⟩, ⟨369, true, (18959/100000)⟩, ⟨689, true, (107031/500000)⟩, ⟨168, true, (17437/125000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨18, true, (325943/1000000)⟩, ⟨48, true, (92377/250000)⟩, ⟨14, true, (81061/200000)⟩, ⟨39, true, (79407/200000)⟩, ⟨29, true, (60089/200000)⟩, ⟨369, true, (18959/100000)⟩, ⟨689, true, (107031/500000)⟩, ⟨168, true, (17437/125000)⟩, ⟨347, true, (114183/1000000)⟩, ⟨157, true, (68891/500000)⟩, ⟨257, true, (16289/125000)⟩, ⟨167, true, (82049/500000)⟩, ⟨17, true, (43861/200000)⟩, ⟨678, true, (135273/1000000)⟩, ⟨69, true, (22889/200000)⟩, ⟨256, true, (108817/1000000)⟩, ⟨379, true, (124859/1000000)⟩, ⟨378, true, (36657/250000)⟩, ⟨169, true, (76389/500000)⟩, ⟨259, true, (135019/1000000)⟩, ⟨38, true, (137323/1000000)⟩, ⟨149, true, (68103/500000)⟩, ⟨359, true, (122739/1000000)⟩, ⟨59, true, (12387/125000)⟩, ⟨57, true, (212333/1000000)⟩, ⟨247, true, (149621/1000000)⟩, ⟨235, true, (205517/1000000)⟩, ⟨246, true, (94187/500000)⟩, ⟨239, true, (198683/1000000)⟩, ⟨234, true, (31121/250000)⟩, ⟨16, true, (93447/1000000)⟩, ⟨469, true, (17293/50000)⟩, ⟨456, true, (19277/62500)⟩, ⟨123, true, (30533/100000)⟩, ⟨37, true, (43819/125000)⟩, ⟨27, true, (308349/1000000)⟩, ⟨124, true, (722199/1000000)⟩, ⟨237, true, (150801/1000000)⟩, ⟨78, false, (270397/500000)⟩, ⟨279, true, (189363/1000000)⟩, ⟨127, true, (19393/50000)⟩, ⟨146, false, (17687/31250)⟩, ⟨579, true, (12141/125000)⟩, ⟨156, true, (21967/125000)⟩, ⟨37, false, (330767/500000)⟩, ⟨158, false, (51562444587/62500000000)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨145, false, (34992459947/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (32756849233/62500000000)⟩, ⟨345, false, (34974194801/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨128, false, (6482637257/7812500000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨89, false, (109437/125000)⟩, ⟨18, false, (374349/500000)⟩, ⟨58, false, (109437/125000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (7411619961/15625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 41, 43, 44, 47, 48, 50, 51, 52, 53, 57, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 47, [82, 81, 13], ⟨78, true, (321273/1000000)⟩⟩, ⟨.polynomial 48, [82, 15, 7], ⟨89, true, (421507/1000000)⟩⟩, ⟨.polynomial 50, [27, 41, 68], ⟨249, true, (26999/62500)⟩⟩, ⟨.polynomial 79, [18, 82, 46], ⟨125, true, (377553/1000000)⟩⟩, ⟨.polynomial 51, [83, 82, 22], ⟨129, true, (169389/500000)⟩⟩, ⟨.polynomial 81, [13, 79, 77], ⟨345, true, (300183/1000000)⟩⟩, ⟨.polynomial 52, [14, 22, 72], ⟨349, true, (166021/500000)⟩⟩, ⟨.polynomial 53, [81, 24, 71], ⟨358, true, (83157/250000)⟩⟩]
def state37 : List Endpoint := [⟨358, true, (83157/250000)⟩, ⟨349, true, (166021/500000)⟩, ⟨345, true, (300183/1000000)⟩, ⟨129, true, (169389/500000)⟩, ⟨125, true, (377553/1000000)⟩, ⟨249, true, (26999/62500)⟩, ⟨89, true, (421507/1000000)⟩, ⟨78, true, (321273/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 54, [77, 76, 19], ⟨146, true, (175049/500000)⟩⟩, ⟨.polynomial 82, [10, 72], ⟨248, true, (120279/1000000)⟩⟩, ⟨.polynomial 56, [45, 48], ⟨28, true, (2271/15625)⟩⟩, ⟨.polynomial 57, [13, 71], ⟨15, true, (32983/250000)⟩⟩, ⟨.polynomial 83, [44, 53], ⟨145, true, (137789/1000000)⟩⟩, ⟨.polynomial 84, [0], ⟨134, false, (862211/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [76, 92, 28, 101, 100, 40, 36], ⟨356, true, (9947/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [77, 93, 29, 102, 49, 52, 31], ⟨367, true, (168149/1000000)⟩⟩]
def state38 : List Endpoint := [⟨367, true, (168149/1000000)⟩, ⟨356, true, (9947/50000)⟩, ⟨134, false, (862211/1000000)⟩, ⟨145, true, (137789/1000000)⟩, ⟨15, true, (32983/250000)⟩, ⟨28, true, (2271/15625)⟩, ⟨248, true, (120279/1000000)⟩, ⟨146, true, (175049/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [78, 94, 30, 103, 40, 26, 58], ⟨567, true, (123349/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [61, 1, 99, 102, 5, 92, 26], ⟨156, true, (176121/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [76, 25, 99, 48, 107, 51, 98], ⟨236, true, (59687/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,1, true⟩, [57, 32, 100, 101, 31, 19], ⟨16, true, (18753/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [76, 11, 99, 47, 39, 90, 85], ⟨569, true, (54923/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [77, 90, 61, 46, 40, 91, 86], ⟨579, true, (3899/40000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [73, 40, 100, 101, 58, 19], ⟨246, true, (9427/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [74, 41, 101, 102, 52, 100, 16], ⟨346, true, (4199/20000)⟩⟩]
def state39 : List Endpoint := [⟨346, true, (4199/20000)⟩, ⟨246, true, (9427/50000)⟩, ⟨579, true, (3899/40000)⟩, ⟨569, true, (54923/500000)⟩, ⟨16, true, (18753/200000)⟩, ⟨236, true, (59687/500000)⟩, ⟨156, true, (176121/1000000)⟩, ⟨567, true, (123349/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [75, 42, 102, 103, 80, 45], ⟨146, false, (56567/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [75, 97, 99, 33, 58, 61, 21], ⟨127, true, (97337/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [76, 98, 100, 34, 7, 3, 41], ⟨267, true, (6191/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [77, 99, 101, 35, 55, 24, 46], ⟨279, true, (194953/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [78, 100, 102, 36, 33, 59, 7], ⟨679, true, (162323/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [78, 93, 46, 103, 49, 88], ⟨78, false, (540427/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [79, 94, 47, 104, 33, 53, 28], ⟨79, true, (209173/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [6, 42, 99, 100, 60, 64, 12], ⟨237, true, (37857/250000)⟩⟩]
def state40 : List Endpoint := [⟨237, true, (37857/250000)⟩, ⟨79, true, (209173/1000000)⟩, ⟨78, false, (540427/1000000)⟩, ⟨679, true, (162323/1000000)⟩, ⟨279, true, (194953/1000000)⟩, ⟨267, true, (6191/50000)⟩, ⟨127, true, (97337/250000)⟩, ⟨146, false, (56567/100000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨237, true, (37857/250000)⟩, ⟨79, true, (209173/1000000)⟩, ⟨78, false, (540427/1000000)⟩, ⟨679, true, (162323/1000000)⟩, ⟨279, true, (194953/1000000)⟩, ⟨267, true, (6191/50000)⟩, ⟨127, true, (97337/250000)⟩, ⟨146, false, (56567/100000)⟩, ⟨346, true, (4199/20000)⟩, ⟨246, true, (9427/50000)⟩, ⟨579, true, (3899/40000)⟩, ⟨569, true, (54923/500000)⟩, ⟨16, true, (18753/200000)⟩, ⟨236, true, (59687/500000)⟩, ⟨156, true, (176121/1000000)⟩, ⟨567, true, (123349/1000000)⟩, ⟨367, true, (168149/1000000)⟩, ⟨356, true, (9947/50000)⟩, ⟨134, false, (862211/1000000)⟩, ⟨145, true, (137789/1000000)⟩, ⟨15, true, (32983/250000)⟩, ⟨28, true, (2271/15625)⟩, ⟨248, true, (120279/1000000)⟩, ⟨146, true, (175049/500000)⟩, ⟨358, true, (83157/250000)⟩, ⟨345, true, (300183/1000000)⟩, ⟨129, true, (169389/500000)⟩, ⟨78, true, (321273/1000000)⟩, ⟨48, true, (92377/250000)⟩, ⟨14, true, (81061/200000)⟩, ⟨29, true, (60089/200000)⟩, ⟨369, true, (18959/100000)⟩, ⟨168, true, (17437/125000)⟩, ⟨157, true, (68891/500000)⟩, ⟨167, true, (82049/500000)⟩, ⟨17, true, (43861/200000)⟩, ⟨59, true, (12387/125000)⟩, ⟨124, true, (722199/1000000)⟩, ⟨37, false, (330767/500000)⟩, ⟨158, false, (51562444587/62500000000)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨145, false, (34992459947/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (32756849233/62500000000)⟩, ⟨345, false, (34974194801/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨128, false, (6482637257/7812500000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨89, false, (109437/125000)⟩, ⟨18, false, (374349/500000)⟩, ⟨58, false, (109437/125000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (7411619961/15625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 31, 33, 34, 36, 37, 39, 41, 43, 44, 55, 68, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [7, 34, 62, 63, 37, 9], ⟨247, true, (149731/1000000)⟩⟩, ⟨.polynomial 60, [77, 16], ⟨58, true, (723199/1000000)⟩⟩, ⟨.polynomial 61, [7, 64], ⟨124, true, (72367/100000)⟩⟩, ⟨.polynomial 62, [84, 79, 8], ⟨27, true, (15491/50000)⟩⟩, ⟨.polynomial 0, [83, 82, 12], ⟨34, true, (7919/20000)⟩⟩, ⟨.polynomial 63, [84, 81, 21], ⟨37, true, (354149/1000000)⟩⟩, ⟨.polynomial 65, [83, 7, 66], ⟨49, true, (395173/1000000)⟩⟩, ⟨.polynomial 88, [19, 82, 39], ⟨18, true, (326261/1000000)⟩⟩]
def state41 : List Endpoint := [⟨18, true, (326261/1000000)⟩, ⟨49, true, (395173/1000000)⟩, ⟨37, true, (354149/1000000)⟩, ⟨34, true, (7919/20000)⟩, ⟨27, true, (15491/50000)⟩, ⟨124, true, (72367/100000)⟩, ⟨58, true, (723199/1000000)⟩, ⟨247, true, (149731/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 67, [21, 81, 75], ⟨123, true, (152687/500000)⟩⟩, ⟨.polynomial 85, [8, 13, 69], ⟨249, true, (109421/250000)⟩⟩, ⟨.polynomial 70, [76, 72, 25], ⟨456, true, (309349/1000000)⟩⟩, ⟨.polynomial 71, [73, 71, 14], ⟨469, true, (348323/1000000)⟩⟩, ⟨.polynomial 89, [47, 87, 4, 88, 14], ⟨16, true, (23471/250000)⟩⟩, ⟨.polynomial 3, [4, 35, 87, 10, 59], ⟨234, true, (31343/250000)⟩⟩, ⟨.polynomial 4, [0, 40, 5, 4, 64], ⟨239, true, (100853/500000)⟩⟩, ⟨.polynomial 5, [12, 87, 5, 88, 60], ⟨246, true, (11857/62500)⟩⟩]
def state42 : List Endpoint := [⟨246, true, (11857/62500)⟩, ⟨239, true, (100853/500000)⟩, ⟨234, true, (31343/250000)⟩, ⟨16, true, (23471/250000)⟩, ⟨469, true, (348323/1000000)⟩, ⟨456, true, (309349/1000000)⟩, ⟨249, true, (109421/250000)⟩, ⟨123, true, (152687/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 6, [7, 40, 90, 85, 58], ⟨235, true, (206571/1000000)⟩⟩, ⟨.polynomial 9, [14, 79, 1, 80, 24], ⟨247, true, (75083/500000)⟩⟩, ⟨.polynomial 10, [98, 76, 16, 86, 61], ⟨57, true, (13281/62500)⟩⟩, ⟨.polynomial 11, [17, 83, 55, 84, 73], ⟨589, true, (110831/1000000)⟩⟩, ⟨.polynomial 74, [40, 0, 18, 79, 59], ⟨59, true, (6203/62500)⟩⟩, ⟨.polynomial 12, [46, 80, 90, 85, 62], ⟨359, true, (61509/500000)⟩⟩, ⟨.polynomial 14, [19, 81, 48, 41, 70], ⟨149, true, (27417/200000)⟩⟩, ⟨.polynomial 15, [44, 47, 21, 97, 70], ⟨38, true, (34667/250000)⟩⟩]
def state43 : List Endpoint := [⟨38, true, (34667/250000)⟩, ⟨149, true, (27417/200000)⟩, ⟨359, true, (61509/500000)⟩, ⟨59, true, (6203/62500)⟩, ⟨589, true, (110831/1000000)⟩, ⟨57, true, (13281/62500)⟩, ⟨247, true, (75083/500000)⟩, ⟨235, true, (206571/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 16, [14, 83, 50, 88, 64], ⟨259, true, (136579/1000000)⟩⟩, ⟨.polynomial 18, [98, 18, 97, 54, 51, 103, 82], ⟨169, true, (153551/1000000)⟩⟩, ⟨.polynomial 19, [94, 54, 84, 21, 50, 103, 80], ⟨378, true, (74001/500000)⟩⟩, ⟨.polynomial 20, [95, 20, 37, 22, 5, 104, 81], ⟨379, true, (62889/500000)⟩⟩, ⟨.polynomial 22, [39, 49, 100, 26, 3, 103, 79], ⟨256, true, (54783/500000)⟩⟩, ⟨.polynomial 75, [107, 55, 17, 111, 22, 102, 79], ⟨69, true, (115267/1000000)⟩⟩, ⟨.polynomial 27, [54, 60, 28, 15, 6, 5, 85], ⟨289, true, (37787/125000)⟩⟩, ⟨.polynomial 28, [109, 0, 106, 21, 59, 103, 87], ⟨468, true, (4661/25000)⟩⟩]
def state44 : List Endpoint := [⟨468, true, (4661/25000)⟩, ⟨289, true, (37787/125000)⟩, ⟨69, true, (115267/1000000)⟩, ⟨256, true, (54783/500000)⟩, ⟨379, true, (62889/500000)⟩, ⟨378, true, (74001/500000)⟩, ⟨169, true, (153551/1000000)⟩, ⟨259, true, (136579/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 29, [108, 1, 59, 104, 107, 36, 88], ⟨678, true, (27509/200000)⟩⟩, ⟨.polynomial 31, [62, 101, 96, 113, 110, 102, 77], ⟨17, true, (109693/500000)⟩⟩, ⟨.polynomial 32, [57, 102, 96, 103, 97, 51, 78], ⟨167, true, (4111/25000)⟩⟩, ⟨.polynomial 34, [21, 68, 32, 103, 26, 101, 53], ⟨257, true, (131029/1000000)⟩⟩, ⟨.polynomial 86, [33, 46, 13, 0, 62, 102, 85], ⟨157, true, (27743/200000)⟩⟩, ⟨.polynomial 76, [32, 95, 114, 61, 31, 102, 90], ⟨347, true, (115013/1000000)⟩⟩, ⟨.polynomial 35, [62, 25, 36, 105, 14, 52, 93], ⟨168, true, (140339/1000000)⟩⟩, ⟨.polynomial 77, [63, 9, 37, 70, 15, 50, 94], ⟨689, true, (3402/15625)⟩⟩]
def state45 : List Endpoint := [⟨689, true, (3402/15625)⟩, ⟨168, true, (140339/1000000)⟩, ⟨347, true, (115013/1000000)⟩, ⟨157, true, (27743/200000)⟩, ⟨257, true, (131029/1000000)⟩, ⟨167, true, (4111/25000)⟩, ⟨17, true, (109693/500000)⟩, ⟨678, true, (27509/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨689, true, (3402/15625)⟩, ⟨168, true, (140339/1000000)⟩, ⟨347, true, (115013/1000000)⟩, ⟨157, true, (27743/200000)⟩, ⟨257, true, (131029/1000000)⟩, ⟨167, true, (4111/25000)⟩, ⟨17, true, (109693/500000)⟩, ⟨678, true, (27509/200000)⟩, ⟨468, true, (4661/25000)⟩, ⟨69, true, (115267/1000000)⟩, ⟨256, true, (54783/500000)⟩, ⟨379, true, (62889/500000)⟩, ⟨378, true, (74001/500000)⟩, ⟨169, true, (153551/1000000)⟩, ⟨259, true, (136579/1000000)⟩, ⟨38, true, (34667/250000)⟩, ⟨149, true, (27417/200000)⟩, ⟨359, true, (61509/500000)⟩, ⟨59, true, (6203/62500)⟩, ⟨57, true, (13281/62500)⟩, ⟨247, true, (75083/500000)⟩, ⟨235, true, (206571/1000000)⟩, ⟨246, true, (11857/62500)⟩, ⟨239, true, (100853/500000)⟩, ⟨234, true, (31343/250000)⟩, ⟨16, true, (23471/250000)⟩, ⟨469, true, (348323/1000000)⟩, ⟨456, true, (309349/1000000)⟩, ⟨123, true, (152687/500000)⟩, ⟨37, true, (354149/1000000)⟩, ⟨27, true, (15491/50000)⟩, ⟨124, true, (72367/100000)⟩, ⟨237, true, (37857/250000)⟩, ⟨78, false, (540427/1000000)⟩, ⟨279, true, (194953/1000000)⟩, ⟨127, true, (97337/250000)⟩, ⟨146, false, (56567/100000)⟩, ⟨579, true, (3899/40000)⟩, ⟨156, true, (176121/1000000)⟩, ⟨37, false, (330767/500000)⟩, ⟨158, false, (51562444587/62500000000)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨145, false, (34992459947/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (32756849233/62500000000)⟩, ⟨345, false, (34974194801/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨128, false, (6482637257/7812500000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨89, false, (109437/125000)⟩, ⟨18, false, (374349/500000)⟩, ⟨58, false, (109437/125000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (7411619961/15625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 34, 36, 37, 40, 42, 44, 46, 47, 50, 54, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 38, [24, 13, 72, 73, 28, 26, 51], ⟨369, true, (38147/200000)⟩⟩, ⟨.polynomial 78, [83, 10, 74], ⟨29, true, (301267/1000000)⟩⟩, ⟨.polynomial 43, [82, 11, 1], ⟨39, true, (199501/500000)⟩⟩, ⟨.polynomial 44, [81, 9, 67], ⟨14, true, (202693/500000)⟩⟩, ⟨.polynomial 45, [83, 80, 12], ⟨48, true, (9311/25000)⟩⟩, ⟨.polynomial 87, [30, 81, 6], ⟨18, true, (327223/1000000)⟩⟩, ⟨.polynomial 47, [83, 82, 13], ⟨78, true, (64709/200000)⟩⟩, ⟨.polynomial 48, [83, 16, 7], ⟨89, true, (85199/200000)⟩⟩]
def state46 : List Endpoint := [⟨89, true, (85199/200000)⟩, ⟨78, true, (64709/200000)⟩, ⟨18, true, (327223/1000000)⟩, ⟨48, true, (9311/25000)⟩, ⟨14, true, (202693/500000)⟩, ⟨39, true, (199501/500000)⟩, ⟨29, true, (301267/1000000)⟩, ⟨369, true, (38147/200000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 50, [28, 42, 69], ⟨249, true, (438119/1000000)⟩⟩, ⟨.polynomial 79, [19, 83, 47], ⟨125, true, (378687/1000000)⟩⟩, ⟨.polynomial 51, [84, 83, 23], ⟨129, true, (339551/1000000)⟩⟩, ⟨.polynomial 81, [13, 80, 78], ⟨345, true, (301013/1000000)⟩⟩, ⟨.polynomial 52, [14, 23, 73], ⟨349, true, (333791/1000000)⟩⟩, ⟨.polynomial 53, [82, 25, 72], ⟨358, true, (167001/500000)⟩⟩, ⟨.polynomial 54, [78, 77, 19], ⟨146, true, (8761/25000)⟩⟩, ⟨.polynomial 82, [10, 73], ⟨248, true, (60617/500000)⟩⟩]
def state47 : List Endpoint := [⟨248, true, (60617/500000)⟩, ⟨146, true, (8761/25000)⟩, ⟨358, true, (167001/500000)⟩, ⟨349, true, (333791/1000000)⟩, ⟨345, true, (301013/1000000)⟩, ⟨129, true, (339551/1000000)⟩, ⟨125, true, (378687/1000000)⟩, ⟨249, true, (438119/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 56, [46, 49], ⟨28, true, (146149/1000000)⟩⟩, ⟨.polynomial 57, [13, 72], ⟨15, true, (65979/500000)⟩⟩, ⟨.polynomial 83, [45, 54], ⟨145, true, (138293/1000000)⟩⟩, ⟨.polynomial 84, [0], ⟨134, false, (861707/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [77, 93, 29, 102, 101, 41, 37], ⟨356, true, (199457/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [78, 94, 30, 103, 50, 53, 32], ⟨367, true, (21187/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [79, 95, 31, 104, 41, 26, 59], ⟨567, true, (123791/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [62, 1, 100, 103, 5, 93, 26], ⟨156, true, (176271/1000000)⟩⟩]
def state48 : List Endpoint := [⟨156, true, (176271/1000000)⟩, ⟨567, true, (123791/1000000)⟩, ⟨367, true, (21187/125000)⟩, ⟨356, true, (199457/1000000)⟩, ⟨134, false, (861707/1000000)⟩, ⟨145, true, (138293/1000000)⟩, ⟨15, true, (65979/500000)⟩, ⟨28, true, (146149/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [77, 25, 100, 49, 108, 52, 99], ⟨236, true, (5969/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,1, true⟩, [58, 32, 101, 102, 31, 19], ⟨16, true, (94063/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [77, 11, 100, 48, 40, 91, 86], ⟨569, true, (110489/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [78, 91, 62, 47, 41, 92, 87], ⟨579, true, (97641/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [74, 41, 101, 102, 59, 19], ⟨246, true, (189783/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [75, 42, 102, 103, 53, 101, 16], ⟨346, true, (210833/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [76, 43, 103, 104, 81, 46], ⟨146, false, (282763/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [76, 98, 100, 33, 59, 62, 21], ⟨127, true, (9749/25000)⟩⟩]
def state49 : List Endpoint := [⟨127, true, (9749/25000)⟩, ⟨146, false, (282763/500000)⟩, ⟨346, true, (210833/1000000)⟩, ⟨246, true, (189783/1000000)⟩, ⟨579, true, (97641/1000000)⟩, ⟨569, true, (110489/1000000)⟩, ⟨16, true, (94063/1000000)⟩, ⟨236, true, (5969/50000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [77, 99, 101, 34, 7, 3, 42], ⟨267, true, (7783/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [78, 100, 102, 35, 56, 24, 47], ⟨279, true, (49379/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [79, 101, 103, 36, 33, 60, 7], ⟨679, true, (163351/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [79, 94, 47, 104, 50, 89], ⟨78, false, (135047/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [80, 95, 48, 105, 33, 54, 28], ⟨79, true, (13151/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [6, 42, 100, 101, 61, 65, 12], ⟨237, true, (37927/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [7, 43, 101, 102, 69, 9], ⟨247, true, (18777/125000)⟩⟩, ⟨.polynomial 60, [116, 16], ⟨58, true, (723641/1000000)⟩⟩]
def state50 : List Endpoint := [⟨58, true, (723641/1000000)⟩, ⟨247, true, (18777/125000)⟩, ⟨237, true, (37927/250000)⟩, ⟨79, true, (13151/62500)⟩, ⟨78, false, (135047/250000)⟩, ⟨679, true, (163351/1000000)⟩, ⟨279, true, (49379/250000)⟩, ⟨267, true, (7783/62500)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨58, true, (723641/1000000)⟩, ⟨247, true, (18777/125000)⟩, ⟨237, true, (37927/250000)⟩, ⟨79, true, (13151/62500)⟩, ⟨78, false, (135047/250000)⟩, ⟨679, true, (163351/1000000)⟩, ⟨279, true, (49379/250000)⟩, ⟨267, true, (7783/62500)⟩, ⟨127, true, (9749/25000)⟩, ⟨146, false, (282763/500000)⟩, ⟨346, true, (210833/1000000)⟩, ⟨579, true, (97641/1000000)⟩, ⟨569, true, (110489/1000000)⟩, ⟨16, true, (94063/1000000)⟩, ⟨236, true, (5969/50000)⟩, ⟨156, true, (176271/1000000)⟩, ⟨567, true, (123791/1000000)⟩, ⟨367, true, (21187/125000)⟩, ⟨356, true, (199457/1000000)⟩, ⟨134, false, (861707/1000000)⟩, ⟨145, true, (138293/1000000)⟩, ⟨15, true, (65979/500000)⟩, ⟨28, true, (146149/1000000)⟩, ⟨248, true, (60617/500000)⟩, ⟨146, true, (8761/25000)⟩, ⟨358, true, (167001/500000)⟩, ⟨345, true, (301013/1000000)⟩, ⟨129, true, (339551/1000000)⟩, ⟨78, true, (64709/200000)⟩, ⟨48, true, (9311/25000)⟩, ⟨14, true, (202693/500000)⟩, ⟨29, true, (301267/1000000)⟩, ⟨369, true, (38147/200000)⟩, ⟨168, true, (140339/1000000)⟩, ⟨157, true, (27743/200000)⟩, ⟨17, true, (109693/500000)⟩, ⟨59, true, (6203/62500)⟩, ⟨37, false, (330767/500000)⟩, ⟨158, false, (51562444587/62500000000)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨145, false, (34992459947/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (32756849233/62500000000)⟩, ⟨345, false, (34974194801/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨128, false, (6482637257/7812500000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨89, false, (109437/125000)⟩, ⟨58, false, (109437/125000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (7411619961/15625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 33, 35, 36, 38, 39, 41, 43, 46, 58, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 61, [7, 60], ⟨124, true, (362189/500000)⟩⟩, ⟨.polynomial 62, [80, 75, 8], ⟨27, true, (4852/15625)⟩⟩, ⟨.polynomial 0, [79, 78, 12], ⟨34, true, (396833/1000000)⟩⟩, ⟨.polynomial 63, [80, 77, 20], ⟨37, true, (44437/125000)⟩⟩, ⟨.polynomial 65, [79, 7, 62], ⟨49, true, (6194/15625)⟩⟩, ⟨.polynomial 88, [18, 78, 38], ⟨18, true, (163701/500000)⟩⟩, ⟨.polynomial 67, [20, 77, 71], ⟨123, true, (15269/50000)⟩⟩, ⟨.polynomial 85, [8, 13, 65], ⟨249, true, (110183/250000)⟩⟩]
def state51 : List Endpoint := [⟨249, true, (110183/250000)⟩, ⟨123, true, (15269/50000)⟩, ⟨18, true, (163701/500000)⟩, ⟨49, true, (6194/15625)⟩, ⟨37, true, (44437/125000)⟩, ⟨34, true, (396833/1000000)⟩, ⟨27, true, (4852/15625)⟩, ⟨124, true, (362189/500000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 70, [72, 68, 24], ⟨456, true, (309791/1000000)⟩⟩, ⟨.polynomial 71, [69, 67, 14], ⟨469, true, (349351/1000000)⟩⟩, ⟨.polynomial 89, [45, 83, 4, 84, 14], ⟨16, true, (11767/125000)⟩⟩, ⟨.polynomial 3, [4, 34, 83, 10, 56], ⟨234, true, (31451/250000)⟩⟩, ⟨.polynomial 4, [0, 39, 5, 4, 61], ⟨239, true, (101527/500000)⟩⟩, ⟨.polynomial 5, [12, 83, 5, 84, 57], ⟨246, true, (7613/40000)⟩⟩, ⟨.polynomial 6, [7, 39, 86, 81, 55], ⟨235, true, (103591/500000)⟩⟩, ⟨.polynomial 9, [14, 75, 1, 76, 24], ⟨247, true, (150421/1000000)⟩⟩]
def state52 : List Endpoint := [⟨247, true, (150421/1000000)⟩, ⟨235, true, (103591/500000)⟩, ⟨246, true, (7613/40000)⟩, ⟨239, true, (101527/500000)⟩, ⟨234, true, (31451/250000)⟩, ⟨16, true, (11767/125000)⟩, ⟨469, true, (349351/1000000)⟩, ⟨456, true, (309791/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 10, [94, 72, 16, 82, 58], ⟨57, true, (106287/500000)⟩⟩, ⟨.polynomial 11, [17, 79, 53, 80, 69], ⟨589, true, (110911/1000000)⟩⟩, ⟨.polynomial 74, [39, 0, 18, 75, 56], ⟨59, true, (49657/500000)⟩⟩, ⟨.polynomial 12, [45, 76, 86, 81, 59], ⟨359, true, (30789/250000)⟩⟩, ⟨.polynomial 14, [19, 77, 47, 40, 67], ⟨149, true, (68749/500000)⟩⟩, ⟨.polynomial 15, [43, 46, 21, 93, 67], ⟨38, true, (139279/1000000)⟩⟩, ⟨.polynomial 16, [14, 79, 49, 84, 61], ⟨259, true, (34313/250000)⟩⟩, ⟨.polynomial 18, [94, 18, 93, 53, 50, 99, 78], ⟨169, true, (76917/500000)⟩⟩]
def state53 : List Endpoint := [⟨169, true, (76917/500000)⟩, ⟨259, true, (34313/250000)⟩, ⟨38, true, (139279/1000000)⟩, ⟨149, true, (68749/500000)⟩, ⟨359, true, (30789/250000)⟩, ⟨59, true, (49657/500000)⟩, ⟨589, true, (110911/1000000)⟩, ⟨57, true, (106287/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 19, [90, 53, 80, 21, 49, 99, 76], ⟨378, true, (74351/500000)⟩⟩, ⟨.polynomial 20, [91, 20, 36, 22, 5, 100, 77], ⟨379, true, (15773/125000)⟩⟩, ⟨.polynomial 22, [38, 48, 96, 26, 3, 99, 76], ⟨256, true, (109893/1000000)⟩⟩, ⟨.polynomial 75, [103, 54, 17, 107, 22, 98, 76], ⟨69, true, (115591/1000000)⟩⟩, ⟨.polynomial 27, [53, 59, 28, 15, 6, 5, 81], ⟨289, true, (304499/1000000)⟩⟩, ⟨.polynomial 28, [105, 0, 102, 21, 58, 99, 83], ⟨468, true, (37563/200000)⟩⟩, ⟨.polynomial 29, [104, 1, 58, 100, 103, 36, 84], ⟨678, true, (17341/125000)⟩⟩, ⟨.polynomial 31, [61, 97, 92, 109, 106, 98, 74], ⟨17, true, (219399/1000000)⟩⟩]
def state54 : List Endpoint := [⟨17, true, (219399/1000000)⟩, ⟨678, true, (17341/125000)⟩, ⟨468, true, (37563/200000)⟩, ⟨289, true, (304499/1000000)⟩, ⟨69, true, (115591/1000000)⟩, ⟨256, true, (109893/1000000)⟩, ⟨379, true, (15773/125000)⟩, ⟨378, true, (74351/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 32, [56, 98, 92, 99, 93, 50, 75], ⟨167, true, (164583/1000000)⟩⟩, ⟨.polynomial 34, [21, 67, 32, 99, 26, 97, 52], ⟨257, true, (32847/250000)⟩⟩, ⟨.polynomial 86, [33, 45, 13, 0, 61, 98, 82], ⟨157, true, (139137/1000000)⟩⟩, ⟨.polynomial 76, [32, 91, 110, 60, 31, 98, 86], ⟨347, true, (28849/250000)⟩⟩, ⟨.polynomial 35, [61, 25, 36, 101, 14, 51, 89], ⟨168, true, (17597/125000)⟩⟩, ⟨.polynomial 77, [62, 9, 37, 69, 15, 49, 90], ⟨689, true, (219253/1000000)⟩⟩, ⟨.polynomial 38, [26, 14, 107, 108, 31, 28, 87], ⟨369, true, (95607/500000)⟩⟩, ⟨.polynomial 78, [118, 11, 109], ⟨29, true, (301591/1000000)⟩⟩]
def state55 : List Endpoint := [⟨29, true, (301591/1000000)⟩, ⟨369, true, (95607/500000)⟩, ⟨689, true, (219253/1000000)⟩, ⟨168, true, (17597/125000)⟩, ⟨347, true, (28849/250000)⟩, ⟨157, true, (139137/1000000)⟩, ⟨257, true, (32847/250000)⟩, ⟨167, true, (164583/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨29, true, (301591/1000000)⟩, ⟨369, true, (95607/500000)⟩, ⟨689, true, (219253/1000000)⟩, ⟨168, true, (17597/125000)⟩, ⟨347, true, (28849/250000)⟩, ⟨157, true, (139137/1000000)⟩, ⟨257, true, (32847/250000)⟩, ⟨167, true, (164583/1000000)⟩, ⟨17, true, (219399/1000000)⟩, ⟨678, true, (17341/125000)⟩, ⟨468, true, (37563/200000)⟩, ⟨69, true, (115591/1000000)⟩, ⟨256, true, (109893/1000000)⟩, ⟨379, true, (15773/125000)⟩, ⟨378, true, (74351/500000)⟩, ⟨169, true, (76917/500000)⟩, ⟨259, true, (34313/250000)⟩, ⟨38, true, (139279/1000000)⟩, ⟨149, true, (68749/500000)⟩, ⟨359, true, (30789/250000)⟩, ⟨59, true, (49657/500000)⟩, ⟨57, true, (106287/500000)⟩, ⟨247, true, (150421/1000000)⟩, ⟨235, true, (103591/500000)⟩, ⟨246, true, (7613/40000)⟩, ⟨239, true, (101527/500000)⟩, ⟨234, true, (31451/250000)⟩, ⟨16, true, (11767/125000)⟩, ⟨469, true, (349351/1000000)⟩, ⟨456, true, (309791/1000000)⟩, ⟨123, true, (15269/50000)⟩, ⟨37, true, (44437/125000)⟩, ⟨27, true, (4852/15625)⟩, ⟨124, true, (362189/500000)⟩, ⟨237, true, (37927/250000)⟩, ⟨78, false, (135047/250000)⟩, ⟨279, true, (49379/250000)⟩, ⟨127, true, (9749/25000)⟩, ⟨146, false, (282763/500000)⟩, ⟨579, true, (97641/1000000)⟩, ⟨236, true, (5969/50000)⟩, ⟨156, true, (176271/1000000)⟩, ⟨37, false, (330767/500000)⟩, ⟨158, false, (51562444587/62500000000)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨145, false, (34992459947/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (32756849233/62500000000)⟩, ⟨345, false, (34974194801/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨128, false, (6482637257/7812500000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨89, false, (109437/125000)⟩, ⟨58, false, (109437/125000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (7411619961/15625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 36, 38, 39, 42, 44, 46, 48, 49, 51, 54, 55, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 43, [82, 11, 1], ⟨39, true, (79961/200000)⟩⟩, ⟨.polynomial 44, [81, 9, 67], ⟨14, true, (405399/1000000)⟩⟩, ⟨.polynomial 45, [83, 80, 12], ⟨48, true, (74763/200000)⟩⟩, ⟨.polynomial 87, [30, 81, 6], ⟨18, true, (40989/125000)⟩⟩, ⟨.polynomial 47, [83, 82, 13], ⟨78, true, (40591/125000)⟩⟩, ⟨.polynomial 48, [83, 16, 7], ⟨89, true, (106961/250000)⟩⟩, ⟨.polynomial 50, [28, 42, 69], ⟨249, true, (440937/1000000)⟩⟩, ⟨.polynomial 79, [19, 83, 48], ⟨125, true, (94791/250000)⟩⟩]
def state56 : List Endpoint := [⟨125, true, (94791/250000)⟩, ⟨249, true, (440937/1000000)⟩, ⟨89, true, (106961/250000)⟩, ⟨78, true, (40591/125000)⟩, ⟨18, true, (40989/125000)⟩, ⟨48, true, (74763/200000)⟩, ⟨14, true, (405399/1000000)⟩, ⟨39, true, (79961/200000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 51, [84, 83, 23], ⟨129, true, (169917/500000)⟩⟩, ⟨.polynomial 81, [13, 80, 78], ⟨345, true, (75349/250000)⟩⟩, ⟨.polynomial 52, [14, 23, 73], ⟨349, true, (16729/50000)⟩⟩, ⟨.polynomial 53, [82, 25, 72], ⟨358, true, (167351/500000)⟩⟩, ⟨.polynomial 54, [78, 77, 19], ⟨146, true, (350583/1000000)⟩⟩, ⟨.polynomial 82, [10, 73], ⟨248, true, (121681/1000000)⟩⟩, ⟨.polynomial 56, [46, 49], ⟨28, true, (29311/200000)⟩⟩, ⟨.polynomial 57, [13, 72], ⟨15, true, (65981/500000)⟩⟩]
def state57 : List Endpoint := [⟨15, true, (65981/500000)⟩, ⟨28, true, (29311/200000)⟩, ⟨248, true, (121681/1000000)⟩, ⟨146, true, (350583/1000000)⟩, ⟨358, true, (167351/500000)⟩, ⟨349, true, (16729/50000)⟩, ⟨345, true, (75349/250000)⟩, ⟨129, true, (169917/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 83, [45, 54], ⟨145, true, (27707/200000)⟩⟩, ⟨.polynomial 84, [0], ⟨134, false, (172293/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [77, 93, 29, 102, 101, 41, 37], ⟨356, true, (199719/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [78, 94, 30, 103, 50, 53, 32], ⟨367, true, (2657/15625)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [79, 95, 31, 104, 41, 26, 59], ⟨567, true, (62001/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [63, 1, 100, 103, 5, 93, 26], ⟨156, true, (176333/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,1, true⟩, [57, 31, 100, 101, 30, 18], ⟨16, true, (47113/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [77, 10, 99, 47, 39, 90, 85], ⟨569, true, (55383/500000)⟩⟩]
def state58 : List Endpoint := [⟨569, true, (55383/500000)⟩, ⟨16, true, (47113/500000)⟩, ⟨156, true, (176333/1000000)⟩, ⟨567, true, (62001/500000)⟩, ⟨367, true, (2657/15625)⟩, ⟨356, true, (199719/1000000)⟩, ⟨134, false, (172293/200000)⟩, ⟨145, true, (27707/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [78, 90, 61, 46, 40, 91, 86], ⟨579, true, (97713/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [74, 40, 100, 101, 58, 18], ⟨246, true, (190359/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [75, 41, 101, 102, 52, 100, 15], ⟨346, true, (211253/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [76, 42, 102, 103, 81, 45], ⟨146, false, (565459/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [76, 97, 99, 32, 58, 61, 20], ⟨127, true, (39023/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [77, 98, 100, 33, 69, 3, 41], ⟨267, true, (62421/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [78, 99, 101, 34, 55, 23, 46], ⟨279, true, (99329/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [79, 100, 102, 35, 32, 59, 7], ⟨679, true, (163787/1000000)⟩⟩]
def state59 : List Endpoint := [⟨679, true, (163787/1000000)⟩, ⟨279, true, (99329/500000)⟩, ⟨267, true, (62421/500000)⟩, ⟨127, true, (39023/100000)⟩, ⟨146, false, (565459/1000000)⟩, ⟨346, true, (211253/1000000)⟩, ⟨246, true, (190359/1000000)⟩, ⟨579, true, (97713/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨679, true, (163787/1000000)⟩, ⟨279, true, (99329/500000)⟩, ⟨267, true, (62421/500000)⟩, ⟨127, true, (39023/100000)⟩, ⟨146, false, (565459/1000000)⟩, ⟨346, true, (211253/1000000)⟩, ⟨246, true, (190359/1000000)⟩, ⟨579, true, (97713/1000000)⟩, ⟨569, true, (55383/500000)⟩, ⟨16, true, (47113/500000)⟩, ⟨156, true, (176333/1000000)⟩, ⟨567, true, (62001/500000)⟩, ⟨367, true, (2657/15625)⟩, ⟨356, true, (199719/1000000)⟩, ⟨134, false, (172293/200000)⟩, ⟨145, true, (27707/200000)⟩, ⟨15, true, (65981/500000)⟩, ⟨28, true, (29311/200000)⟩, ⟨248, true, (121681/1000000)⟩, ⟨146, true, (350583/1000000)⟩, ⟨358, true, (167351/500000)⟩, ⟨345, true, (75349/250000)⟩, ⟨129, true, (169917/500000)⟩, ⟨89, true, (106961/250000)⟩, ⟨78, true, (40591/125000)⟩, ⟨48, true, (74763/200000)⟩, ⟨14, true, (405399/1000000)⟩, ⟨39, true, (79961/200000)⟩, ⟨29, true, (301591/1000000)⟩, ⟨369, true, (95607/500000)⟩, ⟨168, true, (17597/125000)⟩, ⟨157, true, (139137/1000000)⟩, ⟨167, true, (164583/1000000)⟩, ⟨17, true, (219399/1000000)⟩, ⟨378, true, (74351/500000)⟩, ⟨38, true, (139279/1000000)⟩, ⟨59, true, (49657/500000)⟩, ⟨234, true, (31451/250000)⟩, ⟨123, true, (15269/50000)⟩, ⟨124, true, (362189/500000)⟩, ⟨236, true, (5969/50000)⟩, ⟨37, false, (330767/500000)⟩, ⟨158, false, (51562444587/62500000000)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨145, false, (34992459947/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (32756849233/62500000000)⟩, ⟨345, false, (34974194801/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨128, false, (6482637257/7812500000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨89, false, (109437/125000)⟩, ⟨58, false, (109437/125000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (7411619961/15625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 26, 27, 29, 30, 31, 32, 33, 35, 37, 39, 40, 46, 49, 52, 58, 62, 65, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [46, 60, 34, 70, 35, 55], ⟨78, false, (6751/12500)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [47, 61, 35, 71, 28, 37, 24], ⟨79, true, (210929/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [6, 34, 66, 67, 39, 40, 42], ⟨237, true, (949/6250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [7, 35, 67, 68, 42, 9], ⟨247, true, (30089/200000)⟩⟩, ⟨.polynomial 60, [82, 15], ⟨58, true, (180963/250000)⟩⟩, ⟨.polynomial 61, [7, 69], ⟨124, true, (181173/250000)⟩⟩, ⟨.polynomial 62, [89, 84, 8], ⟨27, true, (155421/500000)⟩⟩, ⟨.polynomial 0, [88, 87, 12], ⟨34, true, (397253/1000000)⟩⟩]
def state60 : List Endpoint := [⟨34, true, (397253/1000000)⟩, ⟨27, true, (155421/500000)⟩, ⟨124, true, (181173/250000)⟩, ⟨58, true, (180963/250000)⟩, ⟨247, true, (30089/200000)⟩, ⟨237, true, (949/6250)⟩, ⟨79, true, (210929/1000000)⟩, ⟨78, false, (6751/12500)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 63, [89, 86, 20], ⟨37, true, (22253/62500)⟩⟩, ⟨.polynomial 65, [88, 7, 71], ⟨49, true, (396929/1000000)⟩⟩, ⟨.polynomial 88, [19, 87, 40], ⟨18, true, (164001/500000)⟩⟩, ⟨.polynomial 85, [7, 12, 73], ⟨249, true, (442103/1000000)⟩⟩, ⟨.polynomial 70, [80, 76, 23], ⟨456, true, (155001/500000)⟩⟩, ⟨.polynomial 71, [77, 75, 13], ⟨469, true, (349787/1000000)⟩⟩, ⟨.polynomial 89, [47, 91, 3, 92, 13], ⟨16, true, (4713/50000)⟩⟩, ⟨.polynomial 3, [53, 33, 91, 9, 64], ⟨234, true, (31501/250000)⟩⟩]
def state61 : List Endpoint := [⟨234, true, (31501/250000)⟩, ⟨16, true, (4713/50000)⟩, ⟨469, true, (349787/1000000)⟩, ⟨456, true, (155001/500000)⟩, ⟨249, true, (442103/1000000)⟩, ⟨18, true, (164001/500000)⟩, ⟨49, true, (396929/1000000)⟩, ⟨37, true, (22253/62500)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 4, [0, 38, 54, 4, 69], ⟨239, true, (50913/250000)⟩⟩, ⟨.polynomial 5, [11, 91, 5, 92, 65], ⟨246, true, (190601/1000000)⟩⟩, ⟨.polynomial 6, [56, 38, 94, 89, 63], ⟨235, true, (51873/250000)⟩⟩, ⟨.polynomial 9, [13, 83, 1, 84, 23], ⟨247, true, (18817/125000)⟩⟩, ⟨.polynomial 10, [102, 80, 15, 90, 66], ⟨57, true, (53153/250000)⟩⟩, ⟨.polynomial 11, [16, 87, 57, 88, 77], ⟨589, true, (27737/250000)⟩⟩, ⟨.polynomial 74, [38, 0, 17, 83, 64], ⟨59, true, (6209/62500)⟩⟩, ⟨.polynomial 12, [44, 84, 94, 89, 67], ⟨359, true, (123219/1000000)⟩⟩]
def state62 : List Endpoint := [⟨359, true, (123219/1000000)⟩, ⟨59, true, (6209/62500)⟩, ⟨589, true, (27737/250000)⟩, ⟨57, true, (53153/250000)⟩, ⟨247, true, (18817/125000)⟩, ⟨235, true, (51873/250000)⟩, ⟨246, true, (190601/1000000)⟩, ⟨239, true, (50913/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 14, [18, 85, 46, 39, 75], ⟨149, true, (1721/12500)⟩⟩, ⟨.polynomial 15, [42, 45, 20, 101, 75], ⟨38, true, (139589/1000000)⟩⟩, ⟨.polynomial 16, [14, 87, 48, 92, 69], ⟨259, true, (137543/1000000)⟩⟩, ⟨.polynomial 18, [102, 17, 101, 53, 49, 107, 86], ⟨169, true, (153943/1000000)⟩⟩, ⟨.polynomial 19, [98, 53, 88, 20, 48, 107, 84], ⟨378, true, (74519/500000)⟩⟩, ⟨.polynomial 20, [99, 19, 36, 21, 5, 108, 85], ⟨379, true, (126363/1000000)⟩⟩, ⟨.polynomial 22, [38, 47, 104, 25, 3, 107, 84], ⟨256, true, (110043/1000000)⟩⟩, ⟨.polynomial 75, [111, 53, 17, 115, 21, 106, 84], ⟨69, true, (57861/500000)⟩⟩]
def state63 : List Endpoint := [⟨69, true, (57861/500000)⟩, ⟨256, true, (110043/1000000)⟩, ⟨379, true, (126363/1000000)⟩, ⟨378, true, (74519/500000)⟩, ⟨169, true, (153943/1000000)⟩, ⟨259, true, (137543/1000000)⟩, ⟨38, true, (139589/1000000)⟩, ⟨149, true, (1721/12500)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 27, [52, 60, 27, 15, 6, 5, 89], ⟨289, true, (152751/500000)⟩⟩, ⟨.polynomial 28, [113, 0, 110, 21, 58, 107, 91], ⟨468, true, (37689/200000)⟩⟩, ⟨.polynomial 29, [112, 1, 58, 108, 111, 35, 92], ⟨678, true, (139287/1000000)⟩⟩, ⟨.polynomial 31, [61, 105, 100, 117, 114, 106, 82], ⟨17, true, (219401/1000000)⟩⟩, ⟨.polynomial 32, [55, 106, 100, 107, 101, 49, 83], ⟨167, true, (3293/20000)⟩⟩, ⟨.polynomial 34, [21, 68, 31, 107, 75, 105, 51], ⟨257, true, (131553/1000000)⟩⟩, ⟨.polynomial 86, [32, 45, 13, 0, 60, 106, 90], ⟨157, true, (139317/1000000)⟩⟩, ⟨.polynomial 76, [31, 99, 118, 59, 30, 106, 94], ⟨347, true, (115573/1000000)⟩⟩]
def state64 : List Endpoint := [⟨347, true, (115573/1000000)⟩, ⟨157, true, (139317/1000000)⟩, ⟨257, true, (131553/1000000)⟩, ⟨167, true, (3293/20000)⟩, ⟨17, true, (219401/1000000)⟩, ⟨678, true, (139287/1000000)⟩, ⟨468, true, (37689/200000)⟩, ⟨289, true, (152751/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨347, true, (115573/1000000)⟩, ⟨157, true, (139317/1000000)⟩, ⟨257, true, (131553/1000000)⟩, ⟨167, true, (3293/20000)⟩, ⟨17, true, (219401/1000000)⟩, ⟨678, true, (139287/1000000)⟩, ⟨468, true, (37689/200000)⟩, ⟨69, true, (57861/500000)⟩, ⟨256, true, (110043/1000000)⟩, ⟨379, true, (126363/1000000)⟩, ⟨378, true, (74519/500000)⟩, ⟨169, true, (153943/1000000)⟩, ⟨259, true, (137543/1000000)⟩, ⟨38, true, (139589/1000000)⟩, ⟨149, true, (1721/12500)⟩, ⟨359, true, (123219/1000000)⟩, ⟨59, true, (6209/62500)⟩, ⟨57, true, (53153/250000)⟩, ⟨247, true, (18817/125000)⟩, ⟨235, true, (51873/250000)⟩, ⟨246, true, (190601/1000000)⟩, ⟨239, true, (50913/250000)⟩, ⟨234, true, (31501/250000)⟩, ⟨16, true, (4713/50000)⟩, ⟨469, true, (349787/1000000)⟩, ⟨456, true, (155001/500000)⟩, ⟨37, true, (22253/62500)⟩, ⟨27, true, (155421/500000)⟩, ⟨124, true, (181173/250000)⟩, ⟨58, true, (180963/250000)⟩, ⟨237, true, (949/6250)⟩, ⟨78, false, (6751/12500)⟩, ⟨279, true, (99329/500000)⟩, ⟨127, true, (39023/100000)⟩, ⟨146, false, (565459/1000000)⟩, ⟨579, true, (97713/1000000)⟩, ⟨569, true, (55383/500000)⟩, ⟨156, true, (176333/1000000)⟩, ⟨358, true, (167351/500000)⟩, ⟨369, true, (95607/500000)⟩, ⟨123, true, (15269/50000)⟩, ⟨236, true, (5969/50000)⟩, ⟨37, false, (330767/500000)⟩, ⟨158, false, (51562444587/62500000000)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨145, false, (34992459947/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (32756849233/62500000000)⟩, ⟨345, false, (34974194801/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨128, false, (6482637257/7812500000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨89, false, (109437/125000)⟩, ⟨58, false, (109437/125000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (7411619961/15625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 31, 33, 34, 35, 37, 39, 41, 43, 44, 47, 48, 50, 60, 69, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 35, [38, 23, 29, 70, 13, 37, 58], ⟨168, true, (140993/1000000)⟩⟩, ⟨.polynomial 77, [39, 8, 30, 40, 14, 37, 59], ⟨689, true, (2749/12500)⟩⟩, ⟨.polynomial 38, [24, 13, 76, 77, 42, 26, 56], ⟨369, true, (95709/500000)⟩⟩, ⟨.polynomial 78, [87, 10, 78], ⟨29, true, (150861/500000)⟩⟩, ⟨.polynomial 43, [86, 11, 1], ⟨39, true, (20007/50000)⟩⟩, ⟨.polynomial 44, [85, 9, 71], ⟨14, true, (405401/1000000)⟩⟩, ⟨.polynomial 45, [87, 84, 12], ⟨48, true, (74889/200000)⟩⟩, ⟨.polynomial 87, [30, 85, 6], ⟨18, true, (328253/1000000)⟩⟩]
def state65 : List Endpoint := [⟨18, true, (328253/1000000)⟩, ⟨48, true, (74889/200000)⟩, ⟨14, true, (405401/1000000)⟩, ⟨39, true, (20007/50000)⟩, ⟨29, true, (150861/500000)⟩, ⟨369, true, (95709/500000)⟩, ⟨689, true, (2749/12500)⟩, ⟨168, true, (140993/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 47, [87, 86, 13], ⟨78, true, (325287/1000000)⟩⟩, ⟨.polynomial 48, [87, 16, 7], ⟨89, true, (214321/500000)⟩⟩, ⟨.polynomial 50, [28, 42, 73], ⟨249, true, (221097/500000)⟩⟩, ⟨.polynomial 79, [19, 87, 48], ⟨125, true, (23711/62500)⟩⟩, ⟨.polynomial 51, [88, 87, 23], ⟨129, true, (339943/1000000)⟩⟩, ⟨.polynomial 81, [13, 84, 82], ⟨345, true, (301573/1000000)⟩⟩, ⟨.polynomial 52, [14, 23, 77], ⟨349, true, (41867/125000)⟩⟩, ⟨.polynomial 53, [86, 25, 76], ⟨358, true, (167519/500000)⟩⟩]
def state66 : List Endpoint := [⟨358, true, (167519/500000)⟩, ⟨349, true, (41867/125000)⟩, ⟨345, true, (301573/1000000)⟩, ⟨129, true, (339943/1000000)⟩, ⟨125, true, (23711/62500)⟩, ⟨249, true, (221097/500000)⟩, ⟨89, true, (214321/500000)⟩, ⟨78, true, (325287/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 54, [82, 81, 19], ⟨146, true, (7013/20000)⟩⟩, ⟨.polynomial 82, [10, 77], ⟨248, true, (60943/500000)⟩⟩, ⟨.polynomial 56, [45, 49], ⟨28, true, (9171/62500)⟩⟩, ⟨.polynomial 57, [13, 76], ⟨15, true, (131963/1000000)⟩⟩, ⟨.polynomial 83, [45, 54], ⟨145, true, (138649/1000000)⟩⟩, ⟨.polynomial 84, [0], ⟨134, false, (861351/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [81, 97, 29, 106, 105, 41, 37], ⟨356, true, (199843/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [82, 98, 30, 107, 49, 53, 32], ⟨367, true, (85143/500000)⟩⟩]
def state67 : List Endpoint := [⟨367, true, (85143/500000)⟩, ⟨356, true, (199843/1000000)⟩, ⟨134, false, (861351/1000000)⟩, ⟨145, true, (138649/1000000)⟩, ⟨15, true, (131963/1000000)⟩, ⟨28, true, (9171/62500)⟩, ⟨248, true, (60943/500000)⟩, ⟨146, true, (7013/20000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [83, 99, 31, 108, 41, 26, 59], ⟨567, true, (1939/15625)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [67, 1, 104, 107, 5, 97, 26], ⟨156, true, (176359/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,1, true⟩, [57, 31, 104, 105, 30, 18], ⟨16, true, (2947/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [81, 10, 103, 47, 39, 94, 89], ⟨569, true, (110887/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [82, 94, 61, 46, 40, 95, 90], ⟨579, true, (6109/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [78, 40, 104, 105, 57, 18], ⟨246, true, (38123/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [79, 41, 105, 106, 52, 104, 15], ⟨346, true, (105723/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [80, 42, 106, 107, 85, 45], ⟨146, false, (565429/1000000)⟩⟩]
def state68 : List Endpoint := [⟨146, false, (565429/1000000)⟩, ⟨346, true, (105723/500000)⟩, ⟨246, true, (38123/200000)⟩, ⟨579, true, (6109/62500)⟩, ⟨569, true, (110887/1000000)⟩, ⟨16, true, (2947/31250)⟩, ⟨156, true, (176359/1000000)⟩, ⟨567, true, (1939/15625)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [80, 101, 103, 32, 72, 60, 20], ⟨127, true, (390349/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [81, 102, 104, 33, 74, 3, 41], ⟨267, true, (24997/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [82, 103, 105, 34, 55, 23, 46], ⟨279, true, (199161/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [83, 104, 106, 35, 32, 59, 7], ⟨679, true, (81987/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [83, 97, 46, 107, 49, 92], ⟨78, false, (21601/40000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [84, 98, 47, 108, 32, 53, 27], ⟨79, true, (4223/20000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [6, 41, 103, 104, 60, 78, 79], ⟨237, true, (151901/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [7, 42, 104, 105, 67, 9], ⟨247, true, (75273/500000)⟩⟩]
def state69 : List Endpoint := [⟨247, true, (75273/500000)⟩, ⟨237, true, (151901/1000000)⟩, ⟨79, true, (4223/20000)⟩, ⟨78, false, (21601/40000)⟩, ⟨679, true, (81987/500000)⟩, ⟨279, true, (199161/1000000)⟩, ⟨267, true, (24997/200000)⟩, ⟨127, true, (390349/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨247, true, (75273/500000)⟩, ⟨237, true, (151901/1000000)⟩, ⟨79, true, (4223/20000)⟩, ⟨78, false, (21601/40000)⟩, ⟨679, true, (81987/500000)⟩, ⟨279, true, (199161/1000000)⟩, ⟨267, true, (24997/200000)⟩, ⟨127, true, (390349/1000000)⟩, ⟨146, false, (565429/1000000)⟩, ⟨346, true, (105723/500000)⟩, ⟨579, true, (6109/62500)⟩, ⟨569, true, (110887/1000000)⟩, ⟨16, true, (2947/31250)⟩, ⟨156, true, (176359/1000000)⟩, ⟨567, true, (1939/15625)⟩, ⟨367, true, (85143/500000)⟩, ⟨356, true, (199843/1000000)⟩, ⟨134, false, (861351/1000000)⟩, ⟨145, true, (138649/1000000)⟩, ⟨15, true, (131963/1000000)⟩, ⟨28, true, (9171/62500)⟩, ⟨248, true, (60943/500000)⟩, ⟨146, true, (7013/20000)⟩, ⟨358, true, (167519/500000)⟩, ⟨345, true, (301573/1000000)⟩, ⟨129, true, (339943/1000000)⟩, ⟨78, true, (325287/1000000)⟩, ⟨48, true, (74889/200000)⟩, ⟨14, true, (405401/1000000)⟩, ⟨29, true, (150861/500000)⟩, ⟨369, true, (95709/500000)⟩, ⟨168, true, (140993/1000000)⟩, ⟨157, true, (139317/1000000)⟩, ⟨17, true, (219401/1000000)⟩, ⟨59, true, (6209/62500)⟩, ⟨123, true, (15269/50000)⟩, ⟨236, true, (5969/50000)⟩, ⟨37, false, (330767/500000)⟩, ⟨158, false, (51562444587/62500000000)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨145, false, (34992459947/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (32756849233/62500000000)⟩, ⟨345, false, (34974194801/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨128, false, (6482637257/7812500000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨89, false, (109437/125000)⟩, ⟨58, false, (109437/125000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (7411619961/15625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 31, 33, 34, 36, 37, 39, 41, 44, 56, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 60, [74, 14], ⟨58, true, (361973/500000)⟩⟩, ⟨.polynomial 61, [7, 61], ⟨124, true, (144967/200000)⟩⟩, ⟨.polynomial 62, [81, 76, 8], ⟨27, true, (62197/200000)⟩⟩, ⟨.polynomial 0, [80, 79, 12], ⟨34, true, (198723/500000)⟩⟩, ⟨.polynomial 63, [81, 78, 19], ⟨37, true, (178143/500000)⟩⟩, ⟨.polynomial 65, [80, 7, 63], ⟨49, true, (7943/20000)⟩⟩, ⟨.polynomial 88, [18, 79, 37], ⟨18, true, (328297/1000000)⟩⟩, ⟨.polynomial 85, [7, 12, 65], ⟨249, true, (442707/1000000)⟩⟩]
def state70 : List Endpoint := [⟨249, true, (442707/1000000)⟩, ⟨18, true, (328297/1000000)⟩, ⟨49, true, (7943/20000)⟩, ⟨37, true, (178143/500000)⟩, ⟨34, true, (198723/500000)⟩, ⟨27, true, (62197/200000)⟩, ⟨124, true, (144967/200000)⟩, ⟨58, true, (361973/500000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 70, [72, 68, 22], ⟨456, true, (19381/62500)⟩⟩, ⟨.polynomial 71, [69, 67, 13], ⟨469, true, (174987/500000)⟩⟩, ⟨.polynomial 89, [43, 83, 3, 84, 13], ⟨16, true, (94321/1000000)⟩⟩, ⟨.polynomial 3, [46, 32, 83, 9, 56], ⟨234, true, (25219/200000)⟩⟩, ⟨.polynomial 4, [0, 37, 47, 4, 61], ⟨239, true, (101957/500000)⟩⟩, ⟨.polynomial 5, [11, 83, 5, 84, 57], ⟨246, true, (190723/1000000)⟩⟩, ⟨.polynomial 6, [49, 37, 86, 81, 55], ⟨235, true, (207641/1000000)⟩⟩, ⟨.polynomial 9, [13, 75, 1, 76, 23], ⟨247, true, (37647/250000)⟩⟩]
def state71 : List Endpoint := [⟨247, true, (37647/250000)⟩, ⟨235, true, (207641/1000000)⟩, ⟨246, true, (190723/1000000)⟩, ⟨239, true, (101957/500000)⟩, ⟨234, true, (25219/200000)⟩, ⟨16, true, (94321/1000000)⟩, ⟨469, true, (174987/500000)⟩, ⟨456, true, (19381/62500)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 10, [94, 72, 15, 82, 58], ⟨57, true, (212629/1000000)⟩⟩, ⟨.polynomial 11, [16, 79, 51, 80, 69], ⟨589, true, (22193/200000)⟩⟩, ⟨.polynomial 74, [37, 0, 17, 75, 56], ⟨59, true, (99357/1000000)⟩⟩, ⟨.polynomial 12, [43, 76, 86, 81, 59], ⟨359, true, (123249/1000000)⟩⟩, ⟨.polynomial 14, [18, 77, 45, 38, 67], ⟨149, true, (861/6250)⟩⟩, ⟨.polynomial 15, [41, 44, 20, 93, 67], ⟨38, true, (139731/1000000)⟩⟩, ⟨.polynomial 16, [14, 79, 47, 84, 61], ⟨259, true, (34417/250000)⟩⟩, ⟨.polynomial 18, [94, 17, 93, 51, 48, 99, 78], ⟨169, true, (38497/250000)⟩⟩]
def state72 : List Endpoint := [⟨169, true, (38497/250000)⟩, ⟨259, true, (34417/250000)⟩, ⟨38, true, (139731/1000000)⟩, ⟨149, true, (861/6250)⟩, ⟨359, true, (123249/1000000)⟩, ⟨59, true, (99357/1000000)⟩, ⟨589, true, (22193/200000)⟩, ⟨57, true, (212629/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 19, [90, 51, 80, 20, 47, 99, 76], ⟨378, true, (74597/500000)⟩⟩, ⟨.polynomial 20, [91, 19, 35, 21, 5, 100, 77], ⟨379, true, (63221/500000)⟩⟩, ⟨.polynomial 22, [37, 46, 96, 25, 3, 99, 76], ⟨256, true, (11011/100000)⟩⟩, ⟨.polynomial 75, [103, 52, 17, 107, 21, 98, 76], ⟨69, true, (115777/1000000)⟩⟩, ⟨.polynomial 27, [51, 57, 27, 15, 6, 5, 81], ⟨289, true, (76487/250000)⟩⟩, ⟨.polynomial 28, [105, 0, 102, 21, 56, 99, 83], ⟨468, true, (188727/1000000)⟩⟩, ⟨.polynomial 29, [104, 1, 56, 100, 103, 35, 84], ⟨678, true, (139541/1000000)⟩⟩, ⟨.polynomial 31, [59, 97, 92, 109, 106, 98, 74], ⟨17, true, (109701/500000)⟩⟩]
def state73 : List Endpoint := [⟨17, true, (109701/500000)⟩, ⟨678, true, (139541/1000000)⟩, ⟨468, true, (188727/1000000)⟩, ⟨289, true, (76487/250000)⟩, ⟨69, true, (115777/1000000)⟩, ⟨256, true, (11011/100000)⟩, ⟨379, true, (63221/500000)⟩, ⟨378, true, (74597/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 32, [54, 98, 92, 99, 93, 48, 75], ⟨167, true, (82341/500000)⟩⟩, ⟨.polynomial 34, [21, 65, 31, 99, 68, 97, 50], ⟨257, true, (131627/1000000)⟩⟩, ⟨.polynomial 86, [32, 44, 13, 0, 59, 98, 82], ⟨157, true, (69697/500000)⟩⟩, ⟨.polynomial 76, [31, 91, 110, 58, 30, 98, 86], ⟨347, true, (23131/200000)⟩⟩, ⟨.polynomial 35, [59, 25, 35, 101, 14, 49, 89], ⟨168, true, (17637/125000)⟩⟩, ⟨.polynomial 77, [60, 9, 36, 67, 15, 48, 90], ⟨689, true, (55053/250000)⟩⟩, ⟨.polynomial 38, [26, 14, 107, 108, 73, 28, 87], ⟨369, true, (38301/200000)⟩⟩, ⟨.polynomial 78, [118, 11, 109], ⟨29, true, (301777/1000000)⟩⟩]
def state74 : List Endpoint := [⟨29, true, (301777/1000000)⟩, ⟨369, true, (38301/200000)⟩, ⟨689, true, (55053/250000)⟩, ⟨168, true, (17637/125000)⟩, ⟨347, true, (23131/200000)⟩, ⟨157, true, (69697/500000)⟩, ⟨257, true, (131627/1000000)⟩, ⟨167, true, (82341/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨29, true, (301777/1000000)⟩, ⟨369, true, (38301/200000)⟩, ⟨689, true, (55053/250000)⟩, ⟨168, true, (17637/125000)⟩, ⟨347, true, (23131/200000)⟩, ⟨157, true, (69697/500000)⟩, ⟨257, true, (131627/1000000)⟩, ⟨167, true, (82341/500000)⟩, ⟨17, true, (109701/500000)⟩, ⟨678, true, (139541/1000000)⟩, ⟨468, true, (188727/1000000)⟩, ⟨69, true, (115777/1000000)⟩, ⟨256, true, (11011/100000)⟩, ⟨379, true, (63221/500000)⟩, ⟨378, true, (74597/500000)⟩, ⟨169, true, (38497/250000)⟩, ⟨259, true, (34417/250000)⟩, ⟨38, true, (139731/1000000)⟩, ⟨149, true, (861/6250)⟩, ⟨359, true, (123249/1000000)⟩, ⟨59, true, (99357/1000000)⟩, ⟨57, true, (212629/1000000)⟩, ⟨247, true, (37647/250000)⟩, ⟨235, true, (207641/1000000)⟩, ⟨246, true, (190723/1000000)⟩, ⟨239, true, (101957/500000)⟩, ⟨234, true, (25219/200000)⟩, ⟨16, true, (94321/1000000)⟩, ⟨469, true, (174987/500000)⟩, ⟨456, true, (19381/62500)⟩, ⟨37, true, (178143/500000)⟩, ⟨27, true, (62197/200000)⟩, ⟨124, true, (144967/200000)⟩, ⟨237, true, (151901/1000000)⟩, ⟨78, false, (21601/40000)⟩, ⟨279, true, (199161/1000000)⟩, ⟨127, true, (390349/1000000)⟩, ⟨146, false, (565429/1000000)⟩, ⟨579, true, (6109/62500)⟩, ⟨15, true, (131963/1000000)⟩, ⟨123, true, (15269/50000)⟩, ⟨236, true, (5969/50000)⟩, ⟨37, false, (330767/500000)⟩, ⟨158, false, (51562444587/62500000000)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨145, false, (34992459947/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (32756849233/62500000000)⟩, ⟨345, false, (34974194801/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨128, false, (6482637257/7812500000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨89, false, (109437/125000)⟩, ⟨58, false, (109437/125000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (7411619961/15625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 35, 37, 38, 41, 43, 45, 47, 48, 50, 59, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 43, [82, 11, 1], ⟨39, true, (200141/500000)⟩⟩, ⟨.polynomial 44, [81, 9, 67], ⟨14, true, (202701/500000)⟩⟩, ⟨.polynomial 45, [83, 80, 12], ⟨48, true, (374727/1000000)⟩⟩, ⟨.polynomial 87, [30, 81, 6], ⟨18, true, (328417/1000000)⟩⟩, ⟨.polynomial 47, [83, 82, 13], ⟨78, true, (325541/1000000)⟩⟩, ⟨.polynomial 48, [83, 16, 7], ⟨89, true, (428989/1000000)⟩⟩, ⟨.polynomial 50, [28, 41, 69], ⟨249, true, (442749/1000000)⟩⟩, ⟨.polynomial 51, [83, 82, 22], ⟨129, true, (84997/250000)⟩⟩]
def state75 : List Endpoint := [⟨129, true, (84997/250000)⟩, ⟨249, true, (442749/1000000)⟩, ⟨89, true, (428989/1000000)⟩, ⟨78, true, (325541/1000000)⟩, ⟨18, true, (328417/1000000)⟩, ⟨48, true, (374727/1000000)⟩, ⟨14, true, (202701/500000)⟩, ⟨39, true, (200141/500000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 81, [12, 79, 77], ⟨345, true, (60331/200000)⟩⟩, ⟨.polynomial 52, [13, 22, 72], ⟨349, true, (335097/1000000)⟩⟩, ⟨.polynomial 53, [81, 24, 71], ⟨358, true, (167597/500000)⟩⟩, ⟨.polynomial 54, [77, 76, 18], ⟨146, true, (175341/500000)⟩⟩, ⟨.polynomial 82, [9, 72], ⟨248, true, (60989/500000)⟩⟩, ⟨.polynomial 56, [44, 47], ⟨28, true, (146821/1000000)⟩⟩, ⟨.polynomial 83, [43, 51], ⟨145, true, (1387/10000)⟩⟩, ⟨.polynomial 84, [0], ⟨134, false, (8613/10000)⟩⟩]
def state76 : List Endpoint := [⟨134, false, (8613/10000)⟩, ⟨145, true, (1387/10000)⟩, ⟨28, true, (146821/1000000)⟩, ⟨248, true, (60989/500000)⟩, ⟨146, true, (175341/500000)⟩, ⟨358, true, (167597/500000)⟩, ⟨349, true, (335097/1000000)⟩, ⟨345, true, (60331/200000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [75, 91, 27, 100, 99, 39, 35], ⟨356, true, (99951/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [76, 92, 28, 101, 47, 50, 30], ⟨367, true, (170391/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [77, 93, 29, 102, 39, 24, 56], ⟨567, true, (124137/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [61, 1, 98, 101, 58, 91, 24], ⟨156, true, (17637/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,1, true⟩, [54, 29, 98, 99, 28, 16], ⟨16, true, (47171/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [75, 9, 97, 45, 37, 88, 83], ⟨569, true, (55469/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [76, 88, 58, 44, 38, 89, 84], ⟨579, true, (97757/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [72, 38, 98, 99, 55, 16], ⟨246, true, (190729/1000000)⟩⟩]
def state77 : List Endpoint := [⟨246, true, (190729/1000000)⟩, ⟨579, true, (97757/1000000)⟩, ⟨569, true, (55469/500000)⟩, ⟨16, true, (47171/500000)⟩, ⟨156, true, (17637/100000)⟩, ⟨567, true, (124137/1000000)⟩, ⟨367, true, (170391/1000000)⟩, ⟨356, true, (99951/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [73, 39, 99, 100, 50, 98, 14], ⟨346, true, (211533/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [74, 40, 100, 101, 79, 43], ⟨146, false, (70677/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [74, 95, 97, 30, 67, 2, 38], ⟨267, true, (125049/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [75, 96, 98, 31, 52, 20, 43], ⟨279, true, (9969/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [76, 97, 99, 32, 29, 56, 6], ⟨679, true, (82027/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [76, 90, 43, 100, 46, 85], ⟨78, false, (539999/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [77, 91, 44, 101, 29, 50, 24], ⟨79, true, (42249/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [5, 38, 96, 97, 57, 71, 72], ⟨237, true, (151929/1000000)⟩⟩]
def state78 : List Endpoint := [⟨237, true, (151929/1000000)⟩, ⟨79, true, (42249/200000)⟩, ⟨78, false, (539999/1000000)⟩, ⟨679, true, (82027/500000)⟩, ⟨279, true, (9969/50000)⟩, ⟨267, true, (125049/1000000)⟩, ⟨146, false, (70677/125000)⟩, ⟨346, true, (211533/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨237, true, (151929/1000000)⟩, ⟨79, true, (42249/200000)⟩, ⟨78, false, (539999/1000000)⟩, ⟨679, true, (82027/500000)⟩, ⟨279, true, (9969/50000)⟩, ⟨267, true, (125049/1000000)⟩, ⟨146, false, (70677/125000)⟩, ⟨346, true, (211533/1000000)⟩, ⟨246, true, (190729/1000000)⟩, ⟨579, true, (97757/1000000)⟩, ⟨569, true, (55469/500000)⟩, ⟨16, true, (47171/500000)⟩, ⟨156, true, (17637/100000)⟩, ⟨567, true, (124137/1000000)⟩, ⟨367, true, (170391/1000000)⟩, ⟨356, true, (99951/500000)⟩, ⟨134, false, (8613/10000)⟩, ⟨145, true, (1387/10000)⟩, ⟨28, true, (146821/1000000)⟩, ⟨248, true, (60989/500000)⟩, ⟨146, true, (175341/500000)⟩, ⟨358, true, (167597/500000)⟩, ⟨345, true, (60331/200000)⟩, ⟨129, true, (84997/250000)⟩, ⟨78, true, (325541/1000000)⟩, ⟨48, true, (374727/1000000)⟩, ⟨14, true, (202701/500000)⟩, ⟨29, true, (301777/1000000)⟩, ⟨369, true, (38301/200000)⟩, ⟨168, true, (17637/125000)⟩, ⟨157, true, (69697/500000)⟩, ⟨167, true, (82341/500000)⟩, ⟨17, true, (109701/500000)⟩, ⟨59, true, (99357/1000000)⟩, ⟨124, true, (144967/200000)⟩, ⟨15, true, (131963/1000000)⟩, ⟨123, true, (15269/50000)⟩, ⟨236, true, (5969/50000)⟩, ⟨37, false, (330767/500000)⟩, ⟨158, false, (51562444587/62500000000)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨145, false, (34992459947/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (32756849233/62500000000)⟩, ⟨345, false, (34974194801/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨128, false, (6482637257/7812500000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨89, false, (109437/125000)⟩, ⟨58, false, (109437/125000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (7411619961/15625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 27, 29, 30, 32, 33, 35, 37, 39, 40, 52, 64, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 31, 61, 62, 34, 8], ⟨247, true, (2353/15625)⟩⟩, ⟨.polynomial 60, [76, 14], ⟨58, true, (723987/1000000)⟩⟩, ⟨.polynomial 61, [7, 63], ⟨124, true, (724899/1000000)⟩⟩, ⟨.polynomial 62, [83, 78, 8], ⟨27, true, (311049/1000000)⟩⟩, ⟨.polynomial 0, [82, 81, 11], ⟨34, true, (397533/1000000)⟩⟩, ⟨.polynomial 63, [83, 80, 19], ⟨37, true, (356391/1000000)⟩⟩, ⟨.polynomial 65, [82, 7, 65], ⟨49, true, (79449/200000)⟩⟩, ⟨.polynomial 88, [18, 81, 36], ⟨18, true, (164219/500000)⟩⟩]
def state79 : List Endpoint := [⟨18, true, (164219/500000)⟩, ⟨49, true, (79449/200000)⟩, ⟨37, true, (356391/1000000)⟩, ⟨34, true, (397533/1000000)⟩, ⟨27, true, (311049/1000000)⟩, ⟨124, true, (724899/1000000)⟩, ⟨58, true, (723987/1000000)⟩, ⟨247, true, (2353/15625)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 85, [7, 12, 67], ⟨249, true, (110743/250000)⟩⟩, ⟨.polynomial 71, [70, 68, 12], ⟨469, true, (175027/500000)⟩⟩, ⟨.polynomial 89, [42, 84, 2, 85, 12], ⟨16, true, (1887/20000)⟩⟩, ⟨.polynomial 3, [47, 30, 84, 8, 57], ⟨234, true, (15767/125000)⟩⟩, ⟨.polynomial 4, [0, 35, 48, 3, 62], ⟨239, true, (20403/100000)⟩⟩, ⟨.polynomial 5, [10, 84, 4, 85, 58], ⟨246, true, (23847/125000)⟩⟩, ⟨.polynomial 6, [50, 35, 87, 82, 56], ⟨235, true, (20771/100000)⟩⟩, ⟨.polynomial 9, [12, 76, 1, 77, 21], ⟨247, true, (15061/100000)⟩⟩]
def state80 : List Endpoint := [⟨247, true, (15061/100000)⟩, ⟨235, true, (20771/100000)⟩, ⟨246, true, (23847/125000)⟩, ⟨239, true, (20403/100000)⟩, ⟨234, true, (15767/125000)⟩, ⟨16, true, (1887/20000)⟩, ⟨469, true, (175027/500000)⟩, ⟨249, true, (110743/250000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 10, [95, 73, 14, 83, 59], ⟨57, true, (53159/250000)⟩⟩, ⟨.polynomial 11, [15, 80, 50, 81, 70], ⟨589, true, (27743/250000)⟩⟩, ⟨.polynomial 74, [53, 0, 16, 76, 57], ⟨59, true, (99363/1000000)⟩⟩, ⟨.polynomial 12, [41, 77, 87, 82, 60], ⟨359, true, (61631/500000)⟩⟩, ⟨.polynomial 14, [17, 78, 43, 37, 68], ⟨149, true, (34449/250000)⟩⟩, ⟨.polynomial 15, [39, 42, 19, 94, 68], ⟨38, true, (139797/1000000)⟩⟩, ⟨.polynomial 16, [13, 80, 45, 85, 62], ⟨259, true, (68861/500000)⟩⟩, ⟨.polynomial 18, [95, 16, 94, 49, 46, 100, 79], ⟨169, true, (154007/1000000)⟩⟩]
def state81 : List Endpoint := [⟨169, true, (154007/1000000)⟩, ⟨259, true, (68861/500000)⟩, ⟨38, true, (139797/1000000)⟩, ⟨149, true, (34449/250000)⟩, ⟨359, true, (61631/500000)⟩, ⟨59, true, (99363/1000000)⟩, ⟨589, true, (27743/250000)⟩, ⟨57, true, (53159/250000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 19, [91, 49, 81, 19, 45, 100, 77], ⟨378, true, (29853/200000)⟩⟩, ⟨.polynomial 20, [92, 18, 34, 20, 5, 101, 78], ⟨379, true, (31619/250000)⟩⟩, ⟨.polynomial 22, [36, 44, 97, 24, 3, 100, 77], ⟨256, true, (110139/1000000)⟩⟩, ⟨.polynomial 75, [104, 50, 17, 108, 20, 99, 77], ⟨69, true, (115801/1000000)⟩⟩, ⟨.polynomial 27, [49, 55, 26, 15, 6, 5, 82], ⟨289, true, (76537/250000)⟩⟩, ⟨.polynomial 28, [106, 0, 103, 20, 54, 100, 84], ⟨468, true, (188853/1000000)⟩⟩, ⟨.polynomial 29, [105, 1, 54, 101, 104, 34, 85], ⟨678, true, (69827/500000)⟩⟩, ⟨.polynomial 32, [51, 98, 92, 99, 93, 46, 75], ⟨167, true, (164697/1000000)⟩⟩]
def state82 : List Endpoint := [⟨167, true, (164697/1000000)⟩, ⟨678, true, (69827/500000)⟩, ⟨468, true, (188853/1000000)⟩, ⟨289, true, (76537/250000)⟩, ⟨69, true, (115801/1000000)⟩, ⟨256, true, (110139/1000000)⟩, ⟨379, true, (31619/250000)⟩, ⟨378, true, (29853/200000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨167, true, (164697/1000000)⟩, ⟨678, true, (69827/500000)⟩, ⟨468, true, (188853/1000000)⟩, ⟨69, true, (115801/1000000)⟩, ⟨256, true, (110139/1000000)⟩, ⟨379, true, (31619/250000)⟩, ⟨378, true, (29853/200000)⟩, ⟨169, true, (154007/1000000)⟩, ⟨259, true, (68861/500000)⟩, ⟨38, true, (139797/1000000)⟩, ⟨149, true, (34449/250000)⟩, ⟨359, true, (61631/500000)⟩, ⟨59, true, (99363/1000000)⟩, ⟨57, true, (53159/250000)⟩, ⟨247, true, (15061/100000)⟩, ⟨235, true, (20771/100000)⟩, ⟨246, true, (23847/125000)⟩, ⟨239, true, (20403/100000)⟩, ⟨234, true, (15767/125000)⟩, ⟨16, true, (1887/20000)⟩, ⟨469, true, (175027/500000)⟩, ⟨37, true, (356391/1000000)⟩, ⟨34, true, (397533/1000000)⟩, ⟨27, true, (311049/1000000)⟩, ⟨124, true, (724899/1000000)⟩, ⟨58, true, (723987/1000000)⟩, ⟨237, true, (151929/1000000)⟩, ⟨78, false, (539999/1000000)⟩, ⟨279, true, (9969/50000)⟩, ⟨579, true, (97757/1000000)⟩, ⟨569, true, (55469/500000)⟩, ⟨156, true, (17637/100000)⟩, ⟨134, false, (8613/10000)⟩, ⟨358, true, (167597/500000)⟩, ⟨129, true, (84997/250000)⟩, ⟨14, true, (202701/500000)⟩, ⟨369, true, (38301/200000)⟩, ⟨157, true, (69697/500000)⟩, ⟨17, true, (109701/500000)⟩, ⟨15, true, (131963/1000000)⟩, ⟨123, true, (15269/50000)⟩, ⟨236, true, (5969/50000)⟩, ⟨37, false, (330767/500000)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨358, false, (32756849233/62500000000)⟩, ⟨345, false, (34974194801/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨128, false, (6482637257/7812500000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨58, false, (109437/125000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (7411619961/15625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 26, 27, 28, 29, 30, 32, 34, 36, 41, 42, 44, 48, 53, 55, 58, 60, 62, 64, 67, 68, 69, 70, 72, 75, 76, 77, 78, 79, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 34, [18, 37, 24, 66, 40, 64, 32], ⟨257, true, (131659/1000000)⟩⟩, ⟨.polynomial 86, [25, 30, 11, 0, 35, 65, 50], ⟨157, true, (34857/250000)⟩⟩, ⟨.polynomial 76, [24, 58, 77, 35, 23, 65, 53], ⟨347, true, (28923/250000)⟩⟩, ⟨.polynomial 35, [36, 22, 28, 68, 12, 34, 56], ⟨168, true, (141143/1000000)⟩⟩, ⟨.polynomial 77, [37, 7, 29, 40, 13, 34, 57], ⟨689, true, (220339/1000000)⟩⟩, ⟨.polynomial 38, [23, 12, 74, 75, 45, 25, 55], ⟨369, true, (191543/1000000)⟩⟩, ⟨.polynomial 78, [85, 9, 76], ⟨29, true, (301801/1000000)⟩⟩, ⟨.polynomial 43, [84, 10, 1], ⟨39, true, (50043/125000)⟩⟩]
def state83 : List Endpoint := [⟨39, true, (50043/125000)⟩, ⟨29, true, (301801/1000000)⟩, ⟨369, true, (191543/1000000)⟩, ⟨689, true, (220339/1000000)⟩, ⟨168, true, (141143/1000000)⟩, ⟨347, true, (28923/250000)⟩, ⟨157, true, (34857/250000)⟩, ⟨257, true, (131659/1000000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 45, [84, 81, 10], ⟨48, true, (374853/1000000)⟩⟩, ⟨.polynomial 87, [28, 82, 5], ⟨18, true, (328493/1000000)⟩⟩, ⟨.polynomial 47, [84, 83, 11], ⟨78, true, (162827/500000)⟩⟩, ⟨.polynomial 48, [84, 14, 6], ⟨89, true, (21457/50000)⟩⟩, ⟨.polynomial 50, [26, 40, 70], ⟨249, true, (44299/100000)⟩⟩, ⟨.polynomial 51, [84, 83, 20], ⟨129, true, (340007/1000000)⟩⟩, ⟨.polynomial 52, [11, 19, 72], ⟨349, true, (5237/15625)⟩⟩, ⟨.polynomial 53, [81, 21, 71], ⟨358, true, (67053/200000)⟩⟩]
def state84 : List Endpoint := [⟨358, true, (67053/200000)⟩, ⟨349, true, (5237/15625)⟩, ⟨129, true, (340007/1000000)⟩, ⟨249, true, (44299/100000)⟩, ⟨89, true, (21457/50000)⟩, ⟨78, true, (162827/500000)⟩, ⟨18, true, (328493/1000000)⟩, ⟨48, true, (374853/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 54, [77, 76, 16], ⟨146, true, (350697/1000000)⟩⟩, ⟨.polynomial 82, [8, 72], ⟨248, true, (122019/1000000)⟩⟩, ⟨.polynomial 56, [41, 45], ⟨28, true, (146859/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [73, 89, 22, 98, 97, 34, 30], ⟨356, true, (24991/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [74, 90, 23, 99, 41, 46, 25], ⟨367, true, (170437/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [75, 91, 24, 100, 34, 20, 50], ⟨567, true, (24831/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [64, 1, 96, 99, 61, 89, 20], ⟨156, true, (1411/8000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,1, true⟩, [50, 24, 96, 97, 61, 13], ⟨16, true, (94359/1000000)⟩⟩]
def state85 : List Endpoint := [⟨16, true, (94359/1000000)⟩, ⟨156, true, (1411/8000)⟩, ⟨567, true, (24831/200000)⟩, ⟨367, true, (170437/1000000)⟩, ⟨356, true, (24991/125000)⟩, ⟨28, true, (146859/1000000)⟩, ⟨248, true, (122019/1000000)⟩, ⟨146, true, (350697/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨16, true, (94359/1000000)⟩, ⟨156, true, (1411/8000)⟩, ⟨567, true, (24831/200000)⟩, ⟨367, true, (170437/1000000)⟩, ⟨356, true, (24991/125000)⟩, ⟨28, true, (146859/1000000)⟩, ⟨248, true, (122019/1000000)⟩, ⟨146, true, (350697/1000000)⟩, ⟨358, true, (67053/200000)⟩, ⟨349, true, (5237/15625)⟩, ⟨129, true, (340007/1000000)⟩, ⟨249, true, (44299/100000)⟩, ⟨89, true, (21457/50000)⟩, ⟨78, true, (162827/500000)⟩, ⟨48, true, (374853/1000000)⟩, ⟨39, true, (50043/125000)⟩, ⟨29, true, (301801/1000000)⟩, ⟨369, true, (191543/1000000)⟩, ⟨168, true, (141143/1000000)⟩, ⟨347, true, (28923/250000)⟩, ⟨167, true, (164697/1000000)⟩, ⟨256, true, (110139/1000000)⟩, ⟨378, true, (29853/200000)⟩, ⟨169, true, (154007/1000000)⟩, ⟨259, true, (68861/500000)⟩, ⟨38, true, (139797/1000000)⟩, ⟨149, true, (34449/250000)⟩, ⟨59, true, (99363/1000000)⟩, ⟨246, true, (23847/125000)⟩, ⟨239, true, (20403/100000)⟩, ⟨234, true, (15767/125000)⟩, ⟨469, true, (175027/500000)⟩, ⟨124, true, (724899/1000000)⟩, ⟨14, true, (202701/500000)⟩, ⟨17, true, (109701/500000)⟩, ⟨123, true, (15269/50000)⟩, ⟨236, true, (5969/50000)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨358, false, (32756849233/62500000000)⟩, ⟨345, false, (34974194801/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨128, false, (6482637257/7812500000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨58, false, (109437/125000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 24, 28, 30, 31, 32, 33, 34, 36, 40, 41, 42, 44, 48, 59, 62, 64, 65, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 104] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [43, 7, 64, 28, 24, 55, 50], ⟨569, true, (110961/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [41, 24, 64, 65, 33, 12], ⟨246, true, (190779/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [42, 25, 65, 66, 32, 64, 11], ⟨346, true, (211573/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [43, 26, 66, 67, 46, 29], ⟨146, false, (56541/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [43, 61, 63, 23, 40, 2, 25], ⟨267, true, (31269/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [44, 62, 64, 24, 34, 16, 29], ⟨279, true, (7979/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [45, 63, 65, 25, 23, 37, 5], ⟨679, true, (164089/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [45, 56, 29, 66, 32, 51], ⟨78, false, (134997/250000)⟩⟩]
def state86 : List Endpoint := [⟨78, false, (134997/250000)⟩, ⟨679, true, (164089/1000000)⟩, ⟨279, true, (7979/40000)⟩, ⟨267, true, (31269/250000)⟩, ⟨146, false, (56541/100000)⟩, ⟨346, true, (211573/1000000)⟩, ⟨246, true, (190779/1000000)⟩, ⟨569, true, (110961/1000000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,9, true⟩, [46, 57, 30, 67, 23, 35, 20], ⟨79, true, (211287/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [5, 29, 62, 63, 41, 7], ⟨247, true, (37653/250000)⟩⟩, ⟨.polynomial 60, [77, 12], ⟨58, true, (144801/200000)⟩⟩, ⟨.polynomial 61, [6, 64], ⟨124, true, (362463/500000)⟩⟩, ⟨.polynomial 0, [82, 81, 9], ⟨34, true, (397573/1000000)⟩⟩, ⟨.polynomial 63, [83, 80, 16], ⟨37, true, (356437/1000000)⟩⟩, ⟨.polynomial 65, [82, 5, 65], ⟨49, true, (397287/1000000)⟩⟩, ⟨.polynomial 88, [15, 81, 33], ⟨18, true, (164251/500000)⟩⟩]
def state87 : List Endpoint := [⟨18, true, (164251/500000)⟩, ⟨49, true, (397287/1000000)⟩, ⟨37, true, (356437/1000000)⟩, ⟨34, true, (397573/1000000)⟩, ⟨124, true, (362463/500000)⟩, ⟨58, true, (144801/200000)⟩, ⟨247, true, (37653/250000)⟩, ⟨79, true, (211287/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨18, true, (164251/500000)⟩, ⟨49, true, (397287/1000000)⟩, ⟨37, true, (356437/1000000)⟩, ⟨34, true, (397573/1000000)⟩, ⟨124, true, (362463/500000)⟩, ⟨58, true, (144801/200000)⟩, ⟨247, true, (37653/250000)⟩, ⟨78, false, (134997/250000)⟩, ⟨679, true, (164089/1000000)⟩, ⟨279, true, (7979/40000)⟩, ⟨156, true, (1411/8000)⟩, ⟨356, true, (24991/125000)⟩, ⟨28, true, (146859/1000000)⟩, ⟨248, true, (122019/1000000)⟩, ⟨146, true, (350697/1000000)⟩, ⟨358, true, (67053/200000)⟩, ⟨129, true, (340007/1000000)⟩, ⟨78, true, (162827/500000)⟩, ⟨48, true, (374853/1000000)⟩, ⟨29, true, (301801/1000000)⟩, ⟨14, true, (202701/500000)⟩, ⟨17, true, (109701/500000)⟩, ⟨123, true, (15269/50000)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨345, false, (34974194801/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨128, false, (6482637257/7812500000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨58, false, (109437/125000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 17, 20, 21, 22, 23, 24, 26, 29, 30, 32, 49, 50, 51, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.polynomial 85, [6, 9, 36], ⟨249, true, (443087/1000000)⟩⟩, ⟨.polynomial 71, [39, 37, 9], ⟨469, true, (350089/1000000)⟩⟩, ⟨.polynomial 89, [23, 53, 2, 54, 9], ⟨16, true, (94363/1000000)⟩⟩, ⟨.polynomial 3, [25, 16, 53, 7, 29], ⟨234, true, (63077/500000)⟩⟩, ⟨.polynomial 4, [0, 20, 26, 3, 32], ⟨239, true, (2551/12500)⟩⟩, ⟨.polynomial 5, [9, 53, 4, 54, 30], ⟨246, true, (190799/1000000)⟩⟩, ⟨.polynomial 15, [18, 21, 11, 56, 33], ⟨38, true, (139827/1000000)⟩⟩, ⟨.polynomial 16, [6, 42, 23, 47, 30], ⟨259, true, (68873/500000)⟩⟩]
def state88 : List Endpoint := [⟨259, true, (68873/500000)⟩, ⟨38, true, (139827/1000000)⟩, ⟨246, true, (190799/1000000)⟩, ⟨239, true, (2551/12500)⟩, ⟨234, true, (63077/500000)⟩, ⟨16, true, (94363/1000000)⟩, ⟨469, true, (350089/1000000)⟩, ⟨249, true, (443087/1000000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 18, [57, 9, 56, 28, 24, 62, 41], ⟨169, true, (30803/200000)⟩⟩, ⟨.polynomial 19, [53, 27, 43, 12, 24, 62, 39], ⟨378, true, (149297/1000000)⟩⟩, ⟨.polynomial 27, [25, 29, 15, 5, 3, 2, 41], ⟨289, true, (61247/200000)⟩⟩, ⟨.polynomial 28, [65, 0, 62, 10, 29, 59, 43], ⟨468, true, (47227/250000)⟩⟩, ⟨.polynomial 29, [64, 1, 29, 60, 63, 21, 44], ⟨678, true, (139703/1000000)⟩⟩, ⟨.polynomial 32, [27, 57, 51, 58, 52, 24, 37], ⟨167, true, (5147/31250)⟩⟩, ⟨.polynomial 76, [17, 48, 67, 29, 16, 55, 43], ⟨347, true, (28927/250000)⟩⟩, ⟨.polynomial 35, [30, 12, 20, 58, 8, 25, 46], ⟨168, true, (35291/250000)⟩⟩]
def state89 : List Endpoint := [⟨168, true, (35291/250000)⟩, ⟨347, true, (28927/250000)⟩, ⟨167, true, (5147/31250)⟩, ⟨678, true, (139703/1000000)⟩, ⟨468, true, (47227/250000)⟩, ⟨289, true, (61247/200000)⟩, ⟨378, true, (149297/1000000)⟩, ⟨169, true, (30803/200000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨168, true, (35291/250000)⟩, ⟨347, true, (28927/250000)⟩, ⟨167, true, (5147/31250)⟩, ⟨678, true, (139703/1000000)⟩, ⟨468, true, (47227/250000)⟩, ⟨378, true, (149297/1000000)⟩, ⟨169, true, (30803/200000)⟩, ⟨259, true, (68873/500000)⟩, ⟨246, true, (190799/1000000)⟩, ⟨234, true, (63077/500000)⟩, ⟨16, true, (94363/1000000)⟩, ⟨469, true, (350089/1000000)⟩, ⟨124, true, (362463/500000)⟩, ⟨58, true, (144801/200000)⟩, ⟨78, false, (134997/250000)⟩, ⟨14, true, (202701/500000)⟩, ⟨17, true, (109701/500000)⟩, ⟨123, true, (15269/50000)⟩, ⟨345, false, (34974194801/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 14, 20, 21, 23, 36, 37, 38, 40, 44, 50, 51, 53, 54, 55, 56, 58, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 38, [9, 6, 29, 30, 17, 11, 19], ⟨369, true, (4789/25000)⟩⟩, ⟨.polynomial 45, [37, 34, 5], ⟨48, true, (93727/250000)⟩⟩, ⟨.polynomial 87, [12, 35, 2], ⟨18, true, (328527/1000000)⟩⟩, ⟨.polynomial 47, [37, 36, 6], ⟨78, true, (325703/1000000)⟩⟩, ⟨.polynomial 51, [35, 34, 10], ⟨129, true, (68003/200000)⟩⟩, ⟨.polynomial 81, [6, 32, 31], ⟨345, true, (75427/250000)⟩⟩, ⟨.polynomial 53, [33, 11, 26], ⟨358, true, (335297/1000000)⟩⟩, ⟨.polynomial 54, [31, 30, 9], ⟨146, true, (21919/62500)⟩⟩]
def state90 : List Endpoint := [⟨146, true, (21919/62500)⟩, ⟨358, true, (335297/1000000)⟩, ⟨345, true, (75427/250000)⟩, ⟨129, true, (68003/200000)⟩, ⟨78, true, (325703/1000000)⟩, ⟨18, true, (328527/1000000)⟩, ⟨48, true, (93727/250000)⟩, ⟨369, true, (4789/25000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 90, [2], ⟨135, false, (174573/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,1, true⟩, [23, 12, 42, 43, 25, 6], ⟨16, true, (94367/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [29, 2, 41, 18, 17, 35, 31], ⟨569, true, (110971/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [29, 37, 38, 12, 10, 22, 0], ⟨679, true, (20513/125000)⟩⟩]
def state91 : List Endpoint := [⟨679, true, (20513/125000)⟩, ⟨569, true, (110971/1000000)⟩, ⟨16, true, (94367/1000000)⟩, ⟨135, false, (174573/250000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-93727/250000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-144801/200000),[])]
def factor3 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-328527/1000000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[0]), ((-202701/500000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-15269/50000),[])]
def factor7 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-362463/500000),[])]
def factor8 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-68003/200000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-335297/1000000),[])]
def factor11 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((174573/250000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-94367/1000000),[])]
def factor14 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-20513/125000),[])]
def factor15 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-325703/1000000),[])]
def factor21 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-21919/62500),[])]
def factor22 : Polynomial := [(1,[5]),(-1,[3])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[6]), (1,[1])]
def factor25 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation26
def factor26 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor27 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[2]),(-1,[4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state91, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (93727/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((93727/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (144801/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((144801/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (328527/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((328527/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (202701/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((202701/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (15269/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((15269/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (362463/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((362463/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (68003/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((68003/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (335297/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((335297/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (174573/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((174573/250000):ℚ):ℝ) at he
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
  · have he := hb (⟨16, true, (94367/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((94367/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (20513/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((20513/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (325703/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((325703/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (21919/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((21919/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation26.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation26.rel.index facts true).getD [] = (CoordinateRelation26.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.rel.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨578, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((152803/1000000),(13403/31250)), ((45861/250000),(22201/50000)), ((593583/1000000),(389067/500000)), ((257919/500000),(381349/500000)), ((22877/40000),(381349/500000)), ((167803/250000),(160729/200000)), ((45861/250000),(368307/1000000)), ((238189/1000000),(450839/1000000)), ((331097/500000),(204883/250000)), ((48363/100000),(351947/500000)), ((8747/10000),1), ((152803/1000000),(12721/31250)), ((72267/250000),(479841/1000000)), ((2868/3125),1)]

def box0 : Box := [((3893/31250),(2339/5000)), ((8079/62500),(105231/200000)), ((53263/100000),(54737/62500)), ((95503/200000),(436601/500000)), ((213511/500000),(54737/62500)), ((106211/200000),(436601/500000)), ((8079/62500),(57711/125000)), ((6797/31250),(288593/500000)), ((175471/500000),(220/251)), ((5257/12500),(390121/500000)), ((97549/125000),1), ((3893/31250),(479169/1000000)), ((71183/500000),(31657/55000)), ((356699/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(3893/31250)⟩, ⟨1,3,true,(95503/200000)⟩, ⟨1,11,false,(249147/500000)⟩, ⟨2,10,true,(97549/125000)⟩, ⟨2,11,false,(479169/1000000)⟩, ⟨3,0,false,(21787/40000)⟩, ⟨4,0,false,(2339/5000)⟩, ⟨5,11,true,(3893/31250)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((3893/31250),(2339/5000)), ((8079/62500),(131517/250000)), ((53263/100000),(875773/1000000)), ((95503/200000),(436601/500000)), ((213511/500000),(828277/1000000)), ((280169/500000),(85337/100000)), ((8079/62500),(57711/125000)), ((6797/31250),(288593/500000)), ((175471/500000),(220/251)), ((5257/12500),(390121/500000)), ((408661/500000),1), ((3893/31250),(479169/1000000)), ((19403/100000),(31657/55000)), ((775613/1000000),1)]
def cutGroup1 : List Cut := [⟨6,1,false,(131517/250000)⟩, ⟨7,5,true,(280169/500000)⟩, ⟨8,12,true,(19403/100000)⟩, ⟨9,2,false,(875773/1000000)⟩, ⟨10,10,true,(408661/500000)⟩, ⟨11,4,false,(828277/1000000)⟩, ⟨12,5,false,(85337/100000)⟩, ⟨12,13,true,(775613/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((3893/31250),(2339/5000)), ((8079/62500),(131517/250000)), ((53263/100000),(875773/1000000)), ((95503/200000),(436601/500000)), ((213511/500000),(828277/1000000)), ((280169/500000),(85337/100000)), ((150153/1000000),(461647/1000000)), ((27197/125000),(288593/500000)), ((543493/1000000),(220/251)), ((450279/1000000),(777753/1000000)), ((408661/500000),1), ((3893/31250),(479169/1000000)), ((19403/100000),(31657/55000)), ((775613/1000000),1)]
def cutGroup2 : List Cut := [⟨13,6,true,(129483/1000000)⟩, ⟨14,8,true,(176177/500000)⟩, ⟨15,9,false,(777753/1000000)⟩, ⟨16,7,true,(27197/125000)⟩, ⟨17,6,true,(150153/1000000)⟩, ⟨18,6,false,(461647/1000000)⟩, ⟨19,8,true,(543493/1000000)⟩, ⟨20,9,true,(450279/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((64383/500000),(2339/5000)), ((150153/1000000),(131517/250000)), ((137017/250000),(109049/125000)), ((95503/200000),(828277/1000000)), ((95503/200000),(828277/1000000)), ((280169/500000),(85337/100000)), ((150153/1000000),(461647/1000000)), ((27197/125000),(255911/500000)), ((543493/1000000),(220/251)), ((450279/1000000),(777753/1000000)), ((408661/500000),1), ((3893/31250),(479169/1000000)), ((19403/100000),(31657/55000)), ((775613/1000000),1)]
def cutGroup3 : List Cut := [⟨21,7,false,(255911/500000)⟩, ⟨22,3,false,(85337/100000)⟩, ⟨23,2,false,(109049/125000)⟩, ⟨24,1,true,(150153/1000000)⟩, ⟨25,3,false,(828277/1000000)⟩, ⟨25,4,true,(95503/200000)⟩, ⟨26,2,true,(137017/250000)⟩, ⟨0,0,true,(64383/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((64383/500000),(13999/31250)), ((150153/1000000),(514541/1000000)), ((137017/250000),(109049/125000)), ((124871/250000),(828277/1000000)), ((95503/200000),(828277/1000000)), ((615383/1000000),(85337/100000)), ((150153/1000000),(461647/1000000)), ((27197/125000),(255911/500000)), ((543493/1000000),(220/251)), ((450279/1000000),(777753/1000000)), ((826231/1000000),1), ((64383/500000),(43709/100000)), ((19403/100000),(31657/55000)), ((775613/1000000),1)]
def cutGroup4 : List Cut := [⟨1,3,true,(124871/250000)⟩, ⟨1,11,false,(453369/1000000)⟩, ⟨2,10,true,(826231/1000000)⟩, ⟨2,11,false,(43709/100000)⟩, ⟨4,0,false,(13999/31250)⟩, ⟨5,11,true,(64383/500000)⟩, ⟨6,1,false,(514541/1000000)⟩, ⟨7,5,true,(615383/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((64383/500000),(13999/31250)), ((150153/1000000),(514541/1000000)), ((137017/250000),(202513/250000)), ((124871/250000),(828277/1000000)), ((95503/200000),(792183/1000000)), ((615383/1000000),(417149/500000)), ((150153/1000000),(461647/1000000)), ((27197/125000),(255911/500000)), ((543493/1000000),(220/251)), ((450279/1000000),(777753/1000000)), ((426263/500000),1), ((64383/500000),(43709/100000)), ((46187/200000),(110077/200000)), ((422451/500000),1)]
def cutGroup5 : List Cut := [⟨8,12,true,(46187/200000)⟩, ⟨9,2,false,(17341/20000)⟩, ⟨10,2,false,(202513/250000)⟩, ⟨10,10,true,(426263/500000)⟩, ⟨11,4,false,(792183/1000000)⟩, ⟨12,5,false,(417149/500000)⟩, ⟨12,12,false,(110077/200000)⟩, ⟨12,13,true,(422451/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((64383/500000),(13999/31250)), ((150153/1000000),(514541/1000000)), ((137017/250000),(202513/250000)), ((124871/250000),(828277/1000000)), ((95503/200000),(792183/1000000)), ((615383/1000000),(417149/500000)), ((42377/250000),(439887/1000000)), ((110883/500000),(255911/500000)), ((294499/500000),(414959/500000)), ((454469/1000000),(369013/500000)), ((426263/500000),1), ((64383/500000),(43709/100000)), ((46187/200000),(110077/200000)), ((422451/500000),1)]
def cutGroup6 : List Cut := [⟨27,8,false,(17341/20000)⟩, ⟨15,9,false,(369013/500000)⟩, ⟨16,7,true,(110883/500000)⟩, ⟨17,6,true,(42377/250000)⟩, ⟨18,6,false,(439887/1000000)⟩, ⟨19,8,true,(294499/500000)⟩, ⟨28,8,false,(414959/500000)⟩, ⟨20,9,true,(454469/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((145189/1000000),(13999/31250)), ((42377/250000),(514541/1000000)), ((56681/100000),(202513/250000)), ((124871/250000),(792183/1000000)), ((124871/250000),(792183/1000000)), ((615383/1000000),(417149/500000)), ((42377/250000),(439887/1000000)), ((110883/500000),(241287/500000)), ((294499/500000),(414959/500000)), ((454469/1000000),(369013/500000)), ((426263/500000),1), ((14093/100000),(43709/100000)), ((46187/200000),(110077/200000)), ((422451/500000),1)]
def cutGroup7 : List Cut := [⟨21,7,false,(241287/500000)⟩, ⟨29,0,true,(14093/100000)⟩, ⟨30,11,true,(14093/100000)⟩, ⟨24,1,true,(42377/250000)⟩, ⟨25,3,false,(792183/1000000)⟩, ⟨25,4,true,(124871/250000)⟩, ⟨26,2,true,(56681/100000)⟩, ⟨0,0,true,(145189/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((145189/1000000),(13403/31250)), ((42377/250000),(22201/50000)), ((56681/100000),(202513/250000)), ((257919/500000),(792183/1000000)), ((124871/250000),(792183/1000000)), ((167803/250000),(417149/500000)), ((42377/250000),(439887/1000000)), ((110883/500000),(241287/500000)), ((294499/500000),(414959/500000)), ((454469/1000000),(369013/500000)), ((426263/500000),1), ((145189/1000000),(12721/31250)), ((72267/250000),(110077/200000)), ((422451/500000),1)]
def cutGroup8 : List Cut := [⟨1,3,true,(257919/500000)⟩, ⟨1,11,false,(16691/40000)⟩, ⟨2,11,false,(12721/31250)⟩, ⟨4,0,false,(13403/31250)⟩, ⟨5,11,true,(145189/1000000)⟩, ⟨6,1,false,(22201/50000)⟩, ⟨7,5,true,(167803/250000)⟩, ⟨8,12,true,(72267/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((145189/1000000),(13403/31250)), ((42377/250000),(22201/50000)), ((56681/100000),(389067/500000)), ((257919/500000),(792183/1000000)), ((22877/40000),(381349/500000)), ((167803/250000),(160729/200000)), ((42377/250000),(439887/1000000)), ((110883/500000),(241287/500000)), ((294499/500000),(414959/500000)), ((46609/100000),(369013/500000)), ((8747/10000),1), ((145189/1000000),(12721/31250)), ((72267/250000),(479841/1000000)), ((2868/3125),1)]
def cutGroup9 : List Cut := [⟨10,2,false,(389067/500000)⟩, ⟨10,10,true,(8747/10000)⟩, ⟨11,4,false,(381349/500000)⟩, ⟨12,4,true,(22877/40000)⟩, ⟨12,5,false,(160729/200000)⟩, ⟨12,12,false,(479841/1000000)⟩, ⟨12,13,true,(2868/3125)⟩, ⟨31,9,true,(46609/100000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((145189/1000000),(13403/31250)), ((42377/250000),(22201/50000)), ((56681/100000),(389067/500000)), ((257919/500000),(792183/1000000)), ((22877/40000),(381349/500000)), ((167803/250000),(160729/200000)), ((45861/250000),(368307/1000000)), ((238189/1000000),(450839/1000000)), ((331097/500000),(204883/250000)), ((117723/250000),(351947/500000)), ((8747/10000),1), ((145189/1000000),(12721/31250)), ((72267/250000),(479841/1000000)), ((2868/3125),1)]
def cutGroup10 : List Cut := [⟨15,9,false,(351947/500000)⟩, ⟨16,7,true,(238189/1000000)⟩, ⟨17,6,true,(45861/250000)⟩, ⟨18,6,false,(368307/1000000)⟩, ⟨19,8,true,(331097/500000)⟩, ⟨28,8,false,(204883/250000)⟩, ⟨20,9,true,(117723/250000)⟩, ⟨21,7,false,(450839/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨32,9,true,(48363/100000)⟩, ⟨33,2,true,(22877/40000)⟩, ⟨29,0,true,(152803/1000000)⟩, ⟨30,11,true,(152803/1000000)⟩, ⟨24,1,true,(45861/250000)⟩, ⟨25,3,false,(381349/500000)⟩, ⟨26,2,true,(593583/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state91, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hFQR hHQR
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
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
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
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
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
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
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
  exact coordinate_bounds p hbox hs hstate91


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,7,9) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) false, Bracket.fact (2,5,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-297558512923/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((167695023/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-7790943957/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-95883746149/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((92331099091/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 true
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((1535383033/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-352717187/976562500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-11174628031/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-3464334221/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-87508591633/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-107755864469/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,6) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-2778482547/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((-2832344359/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,7,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-81573834091/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,1,6) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-260167845547/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,6,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((7645121087/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (4,7,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-287003035279/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (5,6,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-1826599537/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (1,6,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-212829451349/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (6,8,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (0,4,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb21 := (Bracket.fact (0,4,6) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨149, false, (201671407767/500000000000)⟩, ⟨148, false, (6150256591/10000000000)⟩, ⟨145, false, (111822859763/250000000000)⟩, ⟨139, false, (144479039721/250000000000)⟩, ⟨138, false, (568246008941/1000000000000)⟩, ⟨358, false, (3244010667/7812500000)⟩, ⟨345, false, (105733878321/250000000000)⟩, ⟨129, false, (94561473509/200000000000)⟩, ⟨128, false, (182724015647/250000000000)⟩, ⟨125, false, (70012398131/100000000000)⟩, ⟨124, false, (199033379633/250000000000)⟩, ⟨235, false, (59469/100000)⟩, ⟨18, false, (325421/500000)⟩, ⟨48, false, (121979/200000)⟩, ⟨14, false, (325421/500000)⟩, ⟨29, false, (14355733863/31250000000)⟩, ⟨24, false, (14427769101/25000000000)⟩, ⟨169, true, (27232633419/250000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (15942469261/40000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (8790944519/40000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (57617765659/100000000000)⟩, ⟨349, true, (178745302347/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (213009980101/1000000000000)⟩, ⟨134, true, (137577551971/250000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨289, true, (11896223459/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (241467799871/500000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨79, true, (95883746149/500000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (20057525163/125000000000)⟩, ⟨58, true, (347/500)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (1141199161/1953125000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (201671407767/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((201671407767/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (6150256591/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((6150256591/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (111822859763/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((111822859763/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (144479039721/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((144479039721/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (568246008941/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((568246008941/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (3244010667/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((3244010667/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (105733878321/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((105733878321/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (94561473509/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((94561473509/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (182724015647/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((182724015647/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (70012398131/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((70012398131/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (199033379633/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((199033379633/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (59469/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((59469/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (325421/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((325421/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (121979/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((121979/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (325421/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((325421/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (14355733863/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((14355733863/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (14427769101/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((14427769101/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    floor_seed hs (1,6,9) true (27232633419/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 9 false
              [(-1,[6, 13]), (1,[5, 6]), (1,[7, 12]), (-1,[5, 12])] ((-27232633419/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (15942469261/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-15942469261/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (8790944519/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-8790944519/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (57617765659/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-57617765659/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (178745302347/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-178745302347/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (213009980101/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-213009980101/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (137577551971/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-137577551971/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,8,9) true (11896223459/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-11896223459/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (241467799871/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-241467799871/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,7,9) true (95883746149/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
              [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-95883746149/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,7) false (20057525163/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 7 true
              [(-1,[5, 8]), (1,[0, 8])] ((-20057525163/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (1141199161/1953125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-1141199161/1953125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,4,1,6,8⟩
def clause : Clause := [[(-1,[14, 68]), (-1,[46, 18]), (1,[48, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,3,4,1,9⟩
def clause : Clause := [[(-1,[234, 129]), (-1,[123, 249]), (1,[239, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,3,1,6,9⟩
def clause : Clause := [[(-1,[123, 269]), (1,[236, 129]), (-1,[239, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,3,1,6,7⟩
def clause : Clause := [[(-1,[134, 467]), (-1,[346, 147]), (1,[347, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(-1,[35, 578]), (1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(-1,[135, 578]), (-1,[357, 158]), (1,[358, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (-1,[57, 147]), (1,[17, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 6 3 5 7 8
def clause : Clause := [[(-1,[357, 68]), (-1,[578, 36]), (1,[378, 56]), (-1,[358, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 9 0 3 5 6
def clause : Clause := [[(-1,[35, 269]), (1,[356, 29]), (-1,[56, 239]), (-1,[36, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(-1,[46, 289]), (1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 4 2 1 6 9
def clause : Clause := [[(-1,[126, 349]), (-1,[169, 234]), (-1,[269, 134]), (1,[129, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (1,[17, 345]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(-1,[146, 357]), (1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 8 2 4 1 6
def clause : Clause := [[(1,[124, 368]), (-1,[146, 238]), (-1,[126, 348]), (-1,[246, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 7 3 1 6 8
def clause : Clause := [[(-1,[136, 478]), (1,[168, 347]), (-1,[368, 147]), (-1,[138, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.supportPent (1,6,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C37

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,6,3,8,4) true (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [54, 53, 34], ⟨34, true, (399009/1000000)⟩⟩, ⟨.polynomial 1, [53, 50, 25], ⟨14, true, (17323/50000)⟩⟩, ⟨.polynomial 1, [16, 54, 26], ⟨17, false, (232421/500000)⟩⟩, ⟨.polynomial 2, [55, 48, 24], ⟨49, true, (377767/1000000)⟩⟩, ⟨.polynomial 3, [43, 42, 21], ⟨129, true, (29493/100000)⟩⟩, ⟨.polynomial 4, [11, 35, 31], ⟨347, false, (29617/125000)⟩⟩, ⟨.polynomial 5, [11, 36, 24], ⟨378, false, (114617/500000)⟩⟩, ⟨.polynomial 6, [5, 53, 60, 55, 20], ⟨16, true, (95373/1000000)⟩⟩]
def state0 : List Endpoint := [⟨16, true, (95373/1000000)⟩, ⟨378, false, (114617/500000)⟩, ⟨347, false, (29617/125000)⟩, ⟨129, true, (29493/100000)⟩, ⟨49, true, (377767/1000000)⟩, ⟨17, false, (232421/500000)⟩, ⟨14, true, (17323/50000)⟩, ⟨34, true, (399009/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [52, 49, 51, 50, 16], ⟨234, true, (24761/200000)⟩⟩, ⟨.polynomial 8, [0, 4, 53, 49, 19], ⟨239, true, (43021/200000)⟩⟩, ⟨.polynomial 9, [54, 48, 0, 49, 17], ⟨236, true, (97189/1000000)⟩⟩, ⟨.polynomial 10, [53, 49, 51, 50, 18], ⟨246, true, (463/2000)⟩⟩, ⟨.polynomial 11, [56, 45, 55, 47, 16], ⟨234, true, (67863/500000)⟩⟩, ⟨.polynomial 12, [57, 42, 56, 44, 24], ⟨138, true, (110499/500000)⟩⟩, ⟨.polynomial 13, [13, 38, 66, 49, 8], ⟨14, true, (186309/500000)⟩⟩, ⟨.polynomial 14, [50, 38, 49, 39, 9], ⟨146, true, (299611/1000000)⟩⟩]
def state1 : List Endpoint := [⟨146, true, (299611/1000000)⟩, ⟨14, true, (186309/500000)⟩, ⟨138, true, (110499/500000)⟩, ⟨234, true, (67863/500000)⟩, ⟨246, true, (463/2000)⟩, ⟨236, true, (97189/1000000)⟩, ⟨239, true, (43021/200000)⟩, ⟨234, true, (24761/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [71, 34, 66, 46, 21], ⟨57, true, (2863/10000)⟩⟩, ⟨.polynomial 16, [53, 36, 48, 42, 19], ⟨359, true, (88903/500000)⟩⟩, ⟨.polynomial 17, [49, 36, 48, 38, 23], ⟨157, true, (27289/125000)⟩⟩, ⟨.polynomial 18, [61, 38, 14, 46, 28], ⟨149, true, (184767/1000000)⟩⟩, ⟨.polynomial 19, [72, 1, 3, 44, 17], ⟨457, true, (25239/250000)⟩⟩, ⟨.polynomial 20, [61, 40, 16, 46, 21], ⟨259, true, (89677/500000)⟩⟩, ⟨.polynomial 21, [61, 18, 60, 7, 17, 75, 38], ⟨169, true, (168449/1000000)⟩⟩, ⟨.polynomial 22, [53, 69, 41, 77, 52, 70, 16], ⟨56, true, (3773/20000)⟩⟩]
def state2 : List Endpoint := [⟨56, true, (3773/20000)⟩, ⟨169, true, (168449/1000000)⟩, ⟨259, true, (89677/500000)⟩, ⟨457, true, (25239/250000)⟩, ⟨149, true, (184767/1000000)⟩, ⟨157, true, (27289/125000)⟩, ⟨359, true, (88903/500000)⟩, ⟨57, true, (2863/10000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def kept3 : List Endpoint := [⟨56, true, (3773/20000)⟩, ⟨169, true, (168449/1000000)⟩, ⟨259, true, (89677/500000)⟩, ⟨457, true, (25239/250000)⟩, ⟨149, true, (184767/1000000)⟩, ⟨359, true, (88903/500000)⟩, ⟨146, true, (299611/1000000)⟩, ⟨14, true, (186309/500000)⟩, ⟨138, true, (110499/500000)⟩, ⟨234, true, (67863/500000)⟩, ⟨246, true, (463/2000)⟩, ⟨236, true, (97189/1000000)⟩, ⟨239, true, (43021/200000)⟩, ⟨16, true, (95373/1000000)⟩, ⟨347, false, (29617/125000)⟩, ⟨148, false, (6150256591/10000000000)⟩, ⟨139, false, (144479039721/250000000000)⟩, ⟨345, false, (105733878321/250000000000)⟩, ⟨129, false, (94561473509/200000000000)⟩, ⟨124, false, (199033379633/250000000000)⟩, ⟨18, false, (325421/500000)⟩, ⟨48, false, (121979/200000)⟩, ⟨14, false, (325421/500000)⟩, ⟨29, false, (14355733863/31250000000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (57617765659/100000000000)⟩, ⟨349, true, (178745302347/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (137577551971/250000000000)⟩, ⟨289, true, (11896223459/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (241467799871/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (1141199161/1953125000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked3 : references state2 [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 14, 16, 18, 25, 27, 30, 31, 34, 36, 37, 38, 39, 43, 46, 47, 48, 52, 54, 55, 56, 57, 59, 61, 62, 63, 64, 67, 70, 75, 76, 77, 78, 79, 80] = some kept3 := by decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [30, 35, 24, 11, 5, 36, 16], ⟨256, true, (136973/1000000)⟩⟩, ⟨.polynomial 24, [45, 36, 1, 13, 44, 3, 24], ⟨356, true, (242931/1000000)⟩⟩, ⟨.polynomial 25, [44, 36, 41, 39, 42, 37, 25], ⟨468, true, (57829/250000)⟩⟩, ⟨.polynomial 26, [39, 34, 4, 12, 38, 36, 21], ⟨346, true, (226917/1000000)⟩⟩, ⟨.polynomial 27, [11, 33, 31, 48, 45, 34, 21], ⟨17, true, (337113/1000000)⟩⟩, ⟨.polynomial 28, [11, 34, 31, 35, 32, 3, 22], ⟨167, true, (245997/1000000)⟩⟩, ⟨.polynomial 29, [12, 44, 42, 38, 16, 14, 25], ⟨368, true, (27531/250000)⟩⟩, ⟨.polynomial 30, [35, 32, 0, 34, 15, 33, 21], ⟨168, true, (20809/125000)⟩⟩]
def state3 : List Endpoint := [⟨168, true, (20809/125000)⟩, ⟨368, true, (27531/250000)⟩, ⟨167, true, (245997/1000000)⟩, ⟨17, true, (337113/1000000)⟩, ⟨346, true, (226917/1000000)⟩, ⟨468, true, (57829/250000)⟩, ⟨356, true, (242931/1000000)⟩, ⟨256, true, (136973/1000000)⟩] ++ kept3
theorem checked3 : replayWithCorners facts clauses kept3 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [51, 50, 4], ⟨34, true, (412917/1000000)⟩⟩, ⟨.polynomial 32, [50, 4, 36], ⟨14, true, (523113/1000000)⟩⟩, ⟨.polynomial 33, [23, 49, 2], ⟨18, true, (70969/200000)⟩⟩, ⟨.polynomial 34, [22, 47, 39], ⟨123, true, (283189/1000000)⟩⟩, ⟨.polynomial 35, [48, 47, 13], ⟨129, true, (354449/1000000)⟩⟩, ⟨.polynomial 36, [40, 39, 7], ⟨146, true, (431997/1000000)⟩⟩, ⟨.polynomial 37, [0, 29], ⟨168, true, (172281/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [37, 42, 10, 56, 6, 48], ⟨347, true, (137637/1000000)⟩⟩]
def state4 : List Endpoint := [⟨347, true, (137637/1000000)⟩, ⟨168, true, (172281/1000000)⟩, ⟨146, true, (431997/1000000)⟩, ⟨129, true, (354449/1000000)⟩, ⟨123, true, (283189/1000000)⟩, ⟨18, true, (70969/200000)⟩, ⟨14, true, (523113/1000000)⟩, ⟨34, true, (412917/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨347, true, (137637/1000000)⟩, ⟨168, true, (172281/1000000)⟩, ⟨146, true, (431997/1000000)⟩, ⟨129, true, (354449/1000000)⟩, ⟨123, true, (283189/1000000)⟩, ⟨18, true, (70969/200000)⟩, ⟨14, true, (523113/1000000)⟩, ⟨167, true, (245997/1000000)⟩, ⟨468, true, (57829/250000)⟩, ⟨256, true, (136973/1000000)⟩, ⟨457, true, (25239/250000)⟩, ⟨149, true, (184767/1000000)⟩, ⟨246, true, (463/2000)⟩, ⟨345, false, (105733878321/250000000000)⟩, ⟨129, false, (94561473509/200000000000)⟩, ⟨124, false, (199033379633/250000000000)⟩, ⟨18, false, (325421/500000)⟩, ⟨48, false, (121979/200000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 10, 13, 15, 19, 20, 26, 33, 34, 35, 36, 37, 42, 43, 45, 51, 52, 54, 55, 58, 61] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [17, 8, 24, 25, 6, 5], ⟨16, true, (1071/8000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [17, 2, 25, 0, 27, 5, 24], ⟨236, true, (7511/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [17, 4, 24, 14, 17], ⟨246, false, (271137/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [18, 5, 25, 15, 6, 14], ⟨169, true, (106957/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [18, 0, 25, 26, 19, 15], ⟨146, false, (111649/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [18, 15, 25, 5, 3, 17, 14], ⟨267, true, (150121/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,6, false⟩, [1, 13, 24, 25, 3, 28], ⟨267, false, (138847/1000000)⟩⟩]
def state5 : List Endpoint := [⟨267, false, (138847/1000000)⟩, ⟨267, true, (150121/1000000)⟩, ⟨146, false, (111649/250000)⟩, ⟨169, true, (106957/500000)⟩, ⟨246, false, (271137/1000000)⟩, ⟨236, true, (7511/62500)⟩, ⟨16, true, (1071/8000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hFQR hHQR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hkept3 := retain_endpoints hstate2 retainChecked3
  have hstate3 := replayWithCorners_sound hs hx hr hkept3 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hkept5 := retain_endpoints hstate4 retainChecked5
  have hstate5 := replayWithCorners_sound hs hx hr hkept5 checked5
  exact false_of_endpoints (index := areaIndex (2,6,7))
    (l := 1) (u := 0) (low := (150121/1000000)) (high := (138847/1000000))
    hstate5 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : False := by
  have hbox := BoundsRppmmm.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hFQR hHQR
  exact Stage1.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hFQR hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rppmmmmpm
