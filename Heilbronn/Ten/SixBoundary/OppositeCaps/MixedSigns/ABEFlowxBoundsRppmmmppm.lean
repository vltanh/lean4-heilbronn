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

/-! The scalar contradiction of the AB/EF route BoundsRppmmmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.BoundsRppmmmppm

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

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (5,6,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (4,6,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,2,8) true, Bracket.fact (7,2,9) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,8) true, Bracket.fact (7,0,9) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb14 := (Bracket.fact (6,8,1) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,8) true) :: (Bracket.fact (7,0,9) false) :: tb6
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨3, .hull 5, .central true, .hull 4, false, true⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨3, .hull 6, .central true, .hull 4, false, true⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩]) ht6 (by rfl)
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (5,6,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,5) true) :: tb14
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht14 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (0,4,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb20 := (Bracket.fact (0,4,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb21 := (Bracket.fact (2,5,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨146, false, (327849/500000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (54737/62500)⟩, ⟨349, false, (50509331583/62500000000)⟩, ⟨134, false, (436601/500000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨128, false, (6482637257/7812500000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (10185464729/15625000000)⟩, ⟨235, false, (23329/31250)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨18, false, (374349/500000)⟩, ⟨58, false, (109437/125000)⟩, ⟨48, false, (374349/500000)⟩, ⟨14, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨13, false, (20490741213/31250000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨12, false, (39393119619/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (63399/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (8247685593/62500000000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨345, true, (7763/62500)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (28738987469/100000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,6) true (327849/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((327849/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (54737/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((54737/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (50509331583/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((50509331583/62500000000))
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
    cap_seed hs (2,3,5) true (23329/31250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((23329/31250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (10185464729/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((10185464729/15625000000))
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
    cap_seed hs (0,4,8) false (374349/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((374349/500000))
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
    cap_seed hs (0,3,9) true (144102514793/171875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((144102514793/171875000000))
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
    cap_seed hs (0,2,1) true (39393119619/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((39393119619/100000000000))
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
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,5) true (7763/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-7763/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (-1,[46, 58]), (1,[48, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,5,9⟩
def clause : Clause := [[(-1,[23, 259]), (1,[25, 239]), (-1,[29, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,3,5,1⟩
def clause : Clause := [[(-1,[239, 159]), (1,[259, 139]), (-1,[129, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 3 5 1 9
def clause : Clause := [[(1,[135, 249]), (-1,[159, 234]), (-1,[139, 245]), (-1,[359, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 1 0 3 5 9
def clause : Clause := [[(-1,[35, 129]), (-1,[359, 12]), (-1,[59, 123]), (1,[39, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 8 3 5 1 9
def clause : Clause := [[(1,[135, 289]), (-1,[159, 238]), (-1,[139, 258]), (-1,[359, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(-1,[46, 289]), (1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 9 0 6 7 8
def clause : Clause := [[(-1,[67, 289]), (1,[678, 29]), (-1,[78, 269]), (-1,[68, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 4 2 1 6 9
def clause : Clause := [[(-1,[126, 349]), (-1,[169, 234]), (-1,[269, 134]), (1,[129, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 7 2 4 1 9
def clause : Clause := [[(-1,[124, 379]), (-1,[149, 237]), (-1,[129, 347]), (1,[249, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (-1,[469, 12]), (1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 3 6 2 5 1 9
def clause : Clause := [[(1,[125, 369]), (-1,[159, 236]), (-1,[129, 356]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨1,0,2,4,7⟩
def clause : Clause := [[(-1,[12, 147]), (-1,[14, 127]), (1,[17, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C45.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C46.terms (by
      have hS := p.triangle_spread (i := 3) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C47.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C74.terms (by
      have h := p.upper_area.1
      norm_num [C74.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [84, 80, 50], ⟨34, true, (158981/500000)⟩⟩, ⟨.polynomial 1, [87, 74, 86, 76, 20], ⟨15, true, (13491/125000)⟩⟩, ⟨.polynomial 2, [84, 73, 82, 78, 18], ⟨56, true, (120861/1000000)⟩⟩, ⟨.polynomial 3, [96, 60, 90, 71, 27], ⟨239, true, (125347/1000000)⟩⟩, ⟨.polynomial 4, [71, 66, 69, 67, 10], ⟨234, true, (27263/250000)⟩⟩, ⟨.polynomial 5, [68, 58, 66, 61, 10], ⟨246, true, (158943/1000000)⟩⟩, ⟨.polynomial 6, [99, 51, 92, 71, 18], ⟨38, true, (98041/1000000)⟩⟩, ⟨.polynomial 7, [74, 56, 72, 58, 20], ⟨138, true, (51297/500000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (51297/500000)⟩, ⟨38, true, (98041/1000000)⟩, ⟨246, true, (158943/1000000)⟩, ⟨234, true, (27263/250000)⟩, ⟨239, true, (125347/1000000)⟩, ⟨56, true, (120861/1000000)⟩, ⟨15, true, (13491/125000)⟩, ⟨34, true, (158981/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [7, 42, 87, 59, 25], ⟨347, true, (18833/200000)⟩⟩, ⟨.polynomial 9, [4, 42, 72, 58, 13], ⟨248, true, (108757/1000000)⟩⟩, ⟨.polynomial 10, [73, 42, 4, 44, 10], ⟨247, true, (4839/40000)⟩⟩, ⟨.polynomial 11, [102, 57, 97, 70, 23], ⟨57, true, (121213/1000000)⟩⟩, ⟨.polynomial 12, [98, 41, 10, 56, 14], ⟨59, true, (54039/500000)⟩⟩, ⟨.polynomial 13, [80, 42, 67, 60, 20], ⟨139, true, (178989/1000000)⟩⟩, ⟨.polynomial 14, [77, 43, 68, 53, 21], ⟨149, true, (30043/250000)⟩⟩, ⟨.polynomial 15, [8, 52, 91, 64, 31], ⟨358, true, (98383/1000000)⟩⟩]
def state1 : List Endpoint := [⟨358, true, (98383/1000000)⟩, ⟨149, true, (30043/250000)⟩, ⟨139, true, (178989/1000000)⟩, ⟨59, true, (54039/500000)⟩, ⟨57, true, (121213/1000000)⟩, ⟨247, true, (4839/40000)⟩, ⟨248, true, (108757/1000000)⟩, ⟨347, true, (18833/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [12, 45, 70, 60, 17], ⟨259, true, (129707/1000000)⟩⟩, ⟨.polynomial 17, [85, 96, 63, 109, 76, 16, 35], ⟨237, true, (7379/62500)⟩⟩, ⟨.polynomial 18, [74, 95, 71, 99, 72, 98, 43], ⟨169, true, (112813/1000000)⟩⟩, ⟨.polynomial 19, [62, 95, 61, 17, 11, 16, 40], ⟨168, true, (49657/500000)⟩⟩, ⟨.polynomial 20, [49, 15, 6, 84, 64, 83, 22], ⟨249, true, (289687/1000000)⟩⟩, ⟨.polynomial 21, [102, 80, 55, 112, 100, 81, 31], ⟨17, true, (113943/1000000)⟩⟩, ⟨.polynomial 22, [108, 76, 66, 112, 9, 89, 29], ⟨39, true, (300347/1000000)⟩⟩, ⟨.polynomial 23, [109, 76, 67, 112, 10, 89, 42], ⟨256, true, (119917/1000000)⟩⟩]
def state2 : List Endpoint := [⟨256, true, (119917/1000000)⟩, ⟨39, true, (300347/1000000)⟩, ⟨17, true, (113943/1000000)⟩, ⟨249, true, (289687/1000000)⟩, ⟨168, true, (49657/500000)⟩, ⟨169, true, (112813/1000000)⟩, ⟨237, true, (7379/62500)⟩, ⟨259, true, (129707/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [68, 112, 11, 6, 1, 83, 45], ⟨279, true, (8459/62500)⟩⟩, ⟨.polynomial 25, [54, 90, 11, 83, 69, 80, 27], ⟨289, true, (2434/15625)⟩⟩, ⟨.polynomial 26, [106, 0, 97, 5, 104, 79, 48], ⟨468, true, (121739/1000000)⟩⟩, ⟨.polynomial 27, [99, 1, 96, 80, 98, 2, 49], ⟨678, true, (95803/1000000)⟩⟩, ⟨.polynomial 28, [84, 76, 9, 23, 81, 79, 33], ⟨346, true, (3477/25000)⟩⟩, ⟨.polynomial 29, [92, 69, 14, 11, 83, 20, 37], ⟨137, true, (12137/100000)⟩⟩, ⟨.polynomial 30, [93, 57, 15, 89, 84, 68, 38], ⟨157, true, (14689/125000)⟩⟩, ⟨.polynomial 31, [26, 12, 82, 84, 98, 62, 40], ⟨369, true, (37527/250000)⟩⟩]
def state3 : List Endpoint := [⟨369, true, (37527/250000)⟩, ⟨157, true, (14689/125000)⟩, ⟨137, true, (12137/100000)⟩, ⟨346, true, (3477/25000)⟩, ⟨678, true, (95803/1000000)⟩, ⟨468, true, (121739/1000000)⟩, ⟨289, true, (2434/15625)⟩, ⟨279, true, (8459/62500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨369, true, (37527/250000)⟩, ⟨157, true, (14689/125000)⟩, ⟨137, true, (12137/100000)⟩, ⟨346, true, (3477/25000)⟩, ⟨678, true, (95803/1000000)⟩, ⟨468, true, (121739/1000000)⟩, ⟨279, true, (8459/62500)⟩, ⟨256, true, (119917/1000000)⟩, ⟨17, true, (113943/1000000)⟩, ⟨168, true, (49657/500000)⟩, ⟨169, true, (112813/1000000)⟩, ⟨237, true, (7379/62500)⟩, ⟨259, true, (129707/1000000)⟩, ⟨358, true, (98383/1000000)⟩, ⟨149, true, (30043/250000)⟩, ⟨139, true, (178989/1000000)⟩, ⟨59, true, (54039/500000)⟩, ⟨57, true, (121213/1000000)⟩, ⟨247, true, (4839/40000)⟩, ⟨248, true, (108757/1000000)⟩, ⟨138, true, (51297/500000)⟩, ⟨246, true, (158943/1000000)⟩, ⟨56, true, (120861/1000000)⟩, ⟨15, true, (13491/125000)⟩, ⟨135, false, (54737/62500)⟩, ⟨349, false, (50509331583/62500000000)⟩, ⟨134, false, (436601/500000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨128, false, (6482637257/7812500000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (10185464729/15625000000)⟩, ⟨235, false, (23329/31250)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨18, false, (374349/500000)⟩, ⟨58, false, (109437/125000)⟩, ⟨48, false, (374349/500000)⟩, ⟨14, false, (374349/500000)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨13, false, (20490741213/31250000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨12, false, (39393119619/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (63399/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨345, true, (7763/62500)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 29, 30, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 78, 79, 81, 83, 84, 85, 88, 91, 95, 97, 99, 102, 103, 104, 105, 106, 108, 111, 112, 115, 116, 117, 118, 119, 121, 122, 125] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [88, 82, 21], ⟨24, true, (344943/1000000)⟩⟩, ⟨.polynomial 33, [89, 23, 8], ⟨25, true, (166889/500000)⟩⟩, ⟨.polynomial 34, [86, 84, 5], ⟨34, true, (8127/25000)⟩⟩, ⟨.polynomial 35, [45, 20, 67], ⟨37, false, (661579/1000000)⟩⟩, ⟨.polynomial 36, [88, 79, 4], ⟨39, true, (84027/250000)⟩⟩, ⟨.polynomial 37, [86, 22, 63], ⟨45, true, (307213/1000000)⟩⟩, ⟨.polynomial 38, [87, 14, 60], ⟨14, true, (299943/1000000)⟩⟩, ⟨.polynomial 39, [89, 83, 12], ⟨48, true, (307739/1000000)⟩⟩]
def state4 : List Endpoint := [⟨48, true, (307739/1000000)⟩, ⟨14, true, (299943/1000000)⟩, ⟨45, true, (307213/1000000)⟩, ⟨39, true, (84027/250000)⟩, ⟨37, false, (661579/1000000)⟩, ⟨34, true, (8127/25000)⟩, ⟨25, true, (166889/500000)⟩, ⟨24, true, (344943/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [85, 84, 12], ⟨78, true, (281803/1000000)⟩⟩, ⟨.polynomial 41, [20, 80, 73], ⟨235, true, (4751/15625)⟩⟩, ⟨.polynomial 42, [28, 16, 61], ⟨249, true, (349319/1000000)⟩⟩, ⟨.polynomial 43, [81, 80, 21], ⟨129, true, (298813/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [57, 19, 34, 100, 90, 0, 62], ⟨169, true, (2581/20000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [56, 82, 88, 101, 99, 3, 76], ⟨356, true, (352949/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [57, 83, 89, 102, 97, 25, 74], ⟨367, true, (128467/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [58, 84, 90, 103, 32, 86, 63], ⟨567, true, (4887/50000)⟩⟩]
def state5 : List Endpoint := [⟨567, true, (4887/50000)⟩, ⟨367, true, (128467/1000000)⟩, ⟨356, true, (352949/1000000)⟩, ⟨169, true, (2581/20000)⟩, ⟨129, true, (298813/1000000)⟩, ⟨249, true, (349319/1000000)⟩, ⟨235, true, (4751/15625)⟩, ⟨78, true, (281803/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [58, 2, 38, 100, 8, 82, 73], ⟨468, true, (8977/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [59, 81, 34, 100, 9, 83, 74], ⟨478, true, (115803/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [59, 80, 97, 102, 9, 79, 65], ⟨678, true, (59889/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [15, 4, 96, 103, 42, 84, 20], ⟨156, true, (156013/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [59, 74, 28, 101, 66, 64], ⟨27, false, (113503/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [60, 75, 29, 102, 20, 93], ⟨247, true, (32263/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [61, 76, 30, 103, 19, 89], ⟨347, true, (95049/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [61, 6, 99, 105, 17, 103], ⟨56, true, (62183/500000)⟩⟩]
def state6 : List Endpoint := [⟨56, true, (62183/500000)⟩, ⟨347, true, (95049/1000000)⟩, ⟨247, true, (32263/250000)⟩, ⟨27, false, (113503/200000)⟩, ⟨156, true, (156013/1000000)⟩, ⟨678, true, (59889/500000)⟩, ⟨478, true, (115803/1000000)⟩, ⟨468, true, (8977/50000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [61, 73, 15, 41, 114, 14, 97], ⟨237, true, (20117/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [61, 34, 101, 104, 115, 99, 98], ⟨236, true, (14513/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [60, 90, 97, 1, 116, 68], ⟨37, false, (323/500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [61, 91, 98, 2, 25, 113], ⟨57, true, (128037/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [62, 92, 99, 3, 115, 23, 44], ⟨79, true, (78889/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [63, 93, 100, 4, 17, 44, 79], ⟨179, true, (129351/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [63, 92, 100, 4, 42, 93, 80], ⟨569, true, (31193/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [63, 89, 102, 9, 100, 83, 0], ⟨679, true, (124011/1000000)⟩⟩]
def state7 : List Endpoint := [⟨679, true, (124011/1000000)⟩, ⟨569, true, (31193/250000)⟩, ⟨179, true, (129351/1000000)⟩, ⟨79, true, (78889/500000)⟩, ⟨57, true, (128037/1000000)⟩, ⟨37, false, (323/500)⟩, ⟨236, true, (14513/125000)⟩, ⟨237, true, (20117/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨679, true, (124011/1000000)⟩, ⟨179, true, (129351/1000000)⟩, ⟨79, true, (78889/500000)⟩, ⟨57, true, (128037/1000000)⟩, ⟨37, false, (323/500)⟩, ⟨236, true, (14513/125000)⟩, ⟨237, true, (20117/125000)⟩, ⟨56, true, (62183/500000)⟩, ⟨347, true, (95049/1000000)⟩, ⟨27, false, (113503/200000)⟩, ⟨156, true, (156013/1000000)⟩, ⟨678, true, (59889/500000)⟩, ⟨478, true, (115803/1000000)⟩, ⟨468, true, (8977/50000)⟩, ⟨567, true, (4887/50000)⟩, ⟨367, true, (128467/1000000)⟩, ⟨169, true, (2581/20000)⟩, ⟨249, true, (349319/1000000)⟩, ⟨14, true, (299943/1000000)⟩, ⟨137, true, (12137/100000)⟩, ⟨256, true, (119917/1000000)⟩, ⟨358, true, (98383/1000000)⟩, ⟨149, true, (30043/250000)⟩, ⟨59, true, (54039/500000)⟩, ⟨248, true, (108757/1000000)⟩, ⟨138, true, (51297/500000)⟩, ⟨135, false, (54737/62500)⟩, ⟨349, false, (50509331583/62500000000)⟩, ⟨134, false, (436601/500000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨128, false, (6482637257/7812500000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (23329/31250)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨58, false, (109437/125000)⟩, ⟨48, false, (374349/500000)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨13, false, (20490741213/31250000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨12, false, (39393119619/100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (63399/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨345, true, (7763/62500)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 21, 25, 34, 39, 45, 46, 48, 51, 52, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 69, 70, 72, 73, 74, 75, 76, 78, 79, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 108, 109, 110, 111, 113, 114, 116, 117, 120, 121, 122] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [31, 10, 65, 20, 68, 21, 25], ⟨368, true, (18997/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [30, 17, 65, 66, 68, 18], ⟨246, true, (17043/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [31, 18, 66, 67, 35, 24], ⟨146, false, (568289/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [31, 53, 22, 11, 61, 55, 50], ⟨579, true, (112809/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [31, 52, 60, 12, 80, 22, 75], ⟨17, true, (69109/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [32, 53, 61, 13, 10, 3, 69], ⟨267, true, (104569/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [33, 54, 62, 14, 63, 57, 22], ⟨167, true, (29661/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [4, 0, 56, 57, 68, 32, 6], ⟨378, true, (47447/500000)⟩⟩]
def state8 : List Endpoint := [⟨378, true, (47447/500000)⟩, ⟨167, true, (29661/250000)⟩, ⟨267, true, (104569/1000000)⟩, ⟨17, true, (69109/500000)⟩, ⟨579, true, (112809/1000000)⟩, ⟨146, false, (568289/1000000)⟩, ⟨246, true, (17043/100000)⟩, ⟨368, true, (18997/200000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 44, [75, 37], ⟨249, true, (77567/200000)⟩⟩, ⟨.polynomial 45, [79, 23], ⟨35, true, (69759/100000)⟩⟩, ⟨.polynomial 46, [80, 24], ⟨58, true, (69759/100000)⟩⟩, ⟨.polynomial 47, [5, 60], ⟨124, true, (704419/1000000)⟩⟩, ⟨.polynomial 48, [89, 19, 32], ⟨25, true, (337283/1000000)⟩⟩, ⟨.polynomial 49, [90, 83, 7], ⟨27, true, (290569/1000000)⟩⟩, ⟨.polynomial 50, [89, 84, 29], ⟨37, true, (314467/1000000)⟩⟩, ⟨.polynomial 51, [88, 18, 69], ⟨45, true, (314037/1000000)⟩⟩]
def state9 : List Endpoint := [⟨45, true, (314037/1000000)⟩, ⟨37, true, (314467/1000000)⟩, ⟨27, true, (290569/1000000)⟩, ⟨25, true, (337283/1000000)⟩, ⟨124, true, (704419/1000000)⟩, ⟨58, true, (69759/100000)⟩, ⟨35, true, (69759/100000)⟩, ⟨249, true, (77567/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [89, 11, 66], ⟨14, true, (162109/500000)⟩⟩, ⟨.polynomial 53, [91, 86, 30], ⟨48, true, (18277/50000)⟩⟩, ⟨.polynomial 54, [91, 20, 66], ⟨49, true, (171889/500000)⟩⟩, ⟨.polynomial 55, [89, 88, 30], ⟨78, true, (152889/500000)⟩⟩, ⟨.polynomial 56, [26, 86, 79], ⟨235, true, (43367/125000)⟩⟩, ⟨.polynomial 57, [26, 86, 78], ⟨123, true, (37763/125000)⟩⟩, ⟨.polynomial 58, [42, 87, 32], ⟨125, true, (36893/100000)⟩⟩, ⟨.polynomial 59, [88, 87, 39], ⟨129, true, (6301/20000)⟩⟩]
def state10 : List Endpoint := [⟨129, true, (6301/20000)⟩, ⟨125, true, (36893/100000)⟩, ⟨123, true, (37763/125000)⟩, ⟨235, true, (43367/125000)⟩, ⟨78, true, (152889/500000)⟩, ⟨49, true, (171889/500000)⟩, ⟨48, true, (18277/50000)⟩, ⟨14, true, (162109/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 60, [83, 80, 20], ⟨359, true, (298809/1000000)⟩⟩, ⟨.polynomial 61, [75, 74, 18], ⟨146, true, (76161/250000)⟩⟩, ⟨.polynomial 62, [75, 74, 26], ⟨469, true, (310011/1000000)⟩⟩, ⟨.polynomial 1, [17, 98, 103, 50, 66], ⟨15, true, (1771/15625)⟩⟩, ⟨.polynomial 2, [12, 97, 102, 17, 66], ⟨56, true, (125659/1000000)⟩⟩, ⟨.polynomial 4, [7, 53, 97, 17, 59], ⟨234, true, (59273/500000)⟩⟩, ⟨.polynomial 5, [18, 94, 21, 95, 59], ⟨246, true, (22303/125000)⟩⟩, ⟨.polynomial 6, [110, 52, 21, 99, 66], ⟨38, true, (99159/1000000)⟩⟩]
def state11 : List Endpoint := [⟨38, true, (99159/1000000)⟩, ⟨246, true, (22303/125000)⟩, ⟨234, true, (59273/500000)⟩, ⟨56, true, (125659/1000000)⟩, ⟨15, true, (1771/15625)⟩, ⟨469, true, (310011/1000000)⟩, ⟨146, true, (76161/250000)⟩, ⟨359, true, (298809/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 7, [10, 93, 100, 94, 68], ⟨138, true, (10589/100000)⟩⟩, ⟨.polynomial 10, [21, 82, 2, 83, 30], ⟨247, true, (36119/250000)⟩⟩, ⟨.polynomial 11, [21, 93, 24, 100, 69], ⟨57, true, (128921/1000000)⟩⟩, ⟨.polynomial 12, [25, 82, 7, 10, 61], ⟨59, true, (28187/250000)⟩⟩, ⟨.polynomial 13, [14, 83, 12, 96, 67], ⟨139, true, (50167/250000)⟩⟩, ⟨.polynomial 14, [25, 84, 13, 92, 68], ⟨149, true, (25367/200000)⟩⟩, ⟨.polynomial 15, [6, 91, 27, 99, 76], ⟨358, true, (12371/125000)⟩⟩, ⟨.polynomial 18, [104, 20, 103, 22, 15, 113, 83], ⟨169, true, (132497/1000000)⟩⟩]
def state12 : List Endpoint := [⟨169, true, (132497/1000000)⟩, ⟨358, true, (12371/125000)⟩, ⟨149, true, (25367/200000)⟩, ⟨139, true, (50167/250000)⟩, ⟨59, true, (28187/250000)⟩, ⟨57, true, (128921/1000000)⟩, ⟨247, true, (36119/250000)⟩, ⟨138, true, (10589/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 21, [23, 106, 90, 27, 113, 17, 74], ⟨17, true, (34721/250000)⟩⟩, ⟨.polynomial 22, [31, 17, 16, 119, 5, 19, 72], ⟨39, true, (338713/1000000)⟩⟩, ⟨.polynomial 63, [116, 18, 15, 120, 23, 107, 75], ⟨69, true, (20637/200000)⟩⟩, ⟨.polynomial 23, [33, 107, 18, 120, 7, 48, 82], ⟨256, true, (126137/1000000)⟩⟩, ⟨.polynomial 24, [19, 30, 8, 50, 2, 110, 85], ⟨279, true, (9739/62500)⟩⟩, ⟨.polynomial 64, [29, 37, 98, 30, 27, 104, 82], ⟨347, true, (3321/31250)⟩⟩, ⟨.polynomial 29, [34, 102, 8, 52, 22, 0, 78], ⟨137, true, (138017/1000000)⟩⟩, ⟨.polynomial 65, [37, 59, 8, 120, 15, 101, 84], ⟨347, true, (113317/1000000)⟩⟩]
def state13 : List Endpoint := [⟨347, true, (113317/1000000)⟩, ⟨137, true, (138017/1000000)⟩, ⟨347, true, (3321/31250)⟩, ⟨279, true, (9739/62500)⟩, ⟨256, true, (126137/1000000)⟩, ⟨69, true, (20637/200000)⟩, ⟨39, true, (338713/1000000)⟩, ⟨17, true, (34721/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨347, true, (113317/1000000)⟩, ⟨137, true, (138017/1000000)⟩, ⟨279, true, (9739/62500)⟩, ⟨256, true, (126137/1000000)⟩, ⟨69, true, (20637/200000)⟩, ⟨17, true, (34721/250000)⟩, ⟨169, true, (132497/1000000)⟩, ⟨358, true, (12371/125000)⟩, ⟨149, true, (25367/200000)⟩, ⟨139, true, (50167/250000)⟩, ⟨59, true, (28187/250000)⟩, ⟨57, true, (128921/1000000)⟩, ⟨247, true, (36119/250000)⟩, ⟨138, true, (10589/100000)⟩, ⟨246, true, (22303/125000)⟩, ⟨234, true, (59273/500000)⟩, ⟨56, true, (125659/1000000)⟩, ⟨15, true, (1771/15625)⟩, ⟨469, true, (310011/1000000)⟩, ⟨146, true, (76161/250000)⟩, ⟨359, true, (298809/1000000)⟩, ⟨129, true, (6301/20000)⟩, ⟨123, true, (37763/125000)⟩, ⟨235, true, (43367/125000)⟩, ⟨78, true, (152889/500000)⟩, ⟨49, true, (171889/500000)⟩, ⟨48, true, (18277/50000)⟩, ⟨37, true, (314467/1000000)⟩, ⟨124, true, (704419/1000000)⟩, ⟨58, true, (69759/100000)⟩, ⟨35, true, (69759/100000)⟩, ⟨378, true, (47447/500000)⟩, ⟨267, true, (104569/1000000)⟩, ⟨579, true, (112809/1000000)⟩, ⟨179, true, (129351/1000000)⟩, ⟨37, false, (323/500)⟩, ⟨237, true, (20117/125000)⟩, ⟨27, false, (113503/200000)⟩, ⟨135, false, (54737/62500)⟩, ⟨349, false, (50509331583/62500000000)⟩, ⟨134, false, (436601/500000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (23329/31250)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨58, false, (109437/125000)⟩, ⟨48, false, (374349/500000)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨13, false, (20490741213/31250000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨12, false, (39393119619/100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (63399/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨345, true, (7763/62500)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 33, 36, 37, 38, 40, 42, 44, 49, 52, 54, 57, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 30, [28, 33, 8, 75, 21, 64, 43], ⟨157, true, (139353/1000000)⟩⟩, ⟨.polynomial 31, [16, 7, 72, 74, 23, 19, 45], ⟨369, true, (172117/1000000)⟩⟩, ⟨.polynomial 66, [87, 6, 75], ⟨29, true, (57837/200000)⟩⟩, ⟨.polynomial 36, [86, 7, 1], ⟨39, true, (184151/500000)⟩⟩, ⟨.polynomial 37, [85, 15, 68], ⟨45, true, (314921/1000000)⟩⟩, ⟨.polynomial 38, [86, 10, 66], ⟨14, true, (81221/250000)⟩⟩, ⟨.polynomial 42, [18, 8, 65], ⟨249, true, (3933/10000)⟩⟩, ⟨.polynomial 43, [81, 80, 13], ⟨129, true, (318497/1000000)⟩⟩]
def state14 : List Endpoint := [⟨129, true, (318497/1000000)⟩, ⟨249, true, (3933/10000)⟩, ⟨14, true, (81221/250000)⟩, ⟨45, true, (314921/1000000)⟩, ⟨39, true, (184151/500000)⟩, ⟨29, true, (57837/200000)⟩, ⟨369, true, (172117/1000000)⟩, ⟨157, true, (139353/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [45, 40, 86, 93, 87, 0, 42], ⟨169, true, (135909/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [62, 82, 13, 94, 39, 32, 29], ⟨356, true, (374793/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [63, 83, 14, 95, 37, 46, 76], ⟨367, true, (142881/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [63, 1, 27, 94, 37, 81, 74], ⟨468, true, (6551/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [64, 2, 28, 95, 41, 19], ⟨568, true, (312731/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [65, 81, 24, 40, 39, 83, 76], ⟨478, true, (6097/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [65, 81, 94, 97, 38, 45, 70], ⟨678, true, (123447/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [50, 4, 93, 98, 32, 84, 14], ⟨156, true, (82087/500000)⟩⟩]
def state15 : List Endpoint := [⟨156, true, (82087/500000)⟩, ⟨678, true, (123447/1000000)⟩, ⟨478, true, (6097/50000)⟩, ⟨568, true, (312731/1000000)⟩, ⟨468, true, (6551/31250)⟩, ⟨367, true, (142881/1000000)⟩, ⟨356, true, (374793/1000000)⟩, ⟨169, true, (135909/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [51, 5, 94, 99, 26, 36, 49], ⟨569, true, (69771/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [66, 5, 94, 99, 12, 46], ⟨56, true, (125769/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [67, 6, 95, 100, 70, 90, 25], ⟨356, false, (19703/31250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [67, 6, 96, 1, 106, 42, 95], ⟨236, true, (59987/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [68, 77, 44, 31, 107, 43, 96], ⟨237, true, (18169/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [67, 89, 96, 0, 13, 30, 79], ⟨179, true, (16813/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [67, 86, 97, 34, 19, 47, 32], ⟨79, true, (167667/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [68, 87, 98, 35, 96, 41, 6], ⟨679, true, (65997/500000)⟩⟩]
def state16 : List Endpoint := [⟨679, true, (65997/500000)⟩, ⟨79, true, (167667/1000000)⟩, ⟨179, true, (16813/125000)⟩, ⟨237, true, (18169/100000)⟩, ⟨236, true, (59987/500000)⟩, ⟨356, false, (19703/31250)⟩, ⟨56, true, (125769/1000000)⟩, ⟨569, true, (69771/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [68, 43, 98, 38, 100, 94, 37], ⟨368, true, (95633/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [66, 16, 98, 99, 53, 18], ⟨246, true, (179317/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [67, 17, 99, 100, 70, 34], ⟨146, false, (567201/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [68, 18, 100, 101, 102, 26, 60], ⟨567, true, (103807/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [68, 89, 29, 28, 48, 90, 86], ⟨579, true, (114919/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [68, 88, 95, 29, 113, 23, 108], ⟨17, true, (141089/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [69, 89, 96, 30, 52, 58, 22], ⟨127, true, (3507/10000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [70, 90, 97, 31, 11, 5, 104], ⟨267, true, (106037/1000000)⟩⟩]
def state17 : List Endpoint := [⟨267, true, (106037/1000000)⟩, ⟨127, true, (3507/10000)⟩, ⟨17, true, (141089/1000000)⟩, ⟨579, true, (114919/1000000)⟩, ⟨567, true, (103807/1000000)⟩, ⟨146, false, (567201/1000000)⟩, ⟨246, true, (179317/1000000)⟩, ⟨368, true, (95633/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨267, true, (106037/1000000)⟩, ⟨127, true, (3507/10000)⟩, ⟨17, true, (141089/1000000)⟩, ⟨579, true, (114919/1000000)⟩, ⟨567, true, (103807/1000000)⟩, ⟨146, false, (567201/1000000)⟩, ⟨246, true, (179317/1000000)⟩, ⟨368, true, (95633/1000000)⟩, ⟨679, true, (65997/500000)⟩, ⟨79, true, (167667/1000000)⟩, ⟨179, true, (16813/125000)⟩, ⟨237, true, (18169/100000)⟩, ⟨236, true, (59987/500000)⟩, ⟨356, false, (19703/31250)⟩, ⟨56, true, (125769/1000000)⟩, ⟨156, true, (82087/500000)⟩, ⟨678, true, (123447/1000000)⟩, ⟨478, true, (6097/50000)⟩, ⟨468, true, (6551/31250)⟩, ⟨367, true, (142881/1000000)⟩, ⟨356, true, (374793/1000000)⟩, ⟨169, true, (135909/1000000)⟩, ⟨39, true, (184151/500000)⟩, ⟨347, true, (113317/1000000)⟩, ⟨279, true, (9739/62500)⟩, ⟨256, true, (126137/1000000)⟩, ⟨358, true, (12371/125000)⟩, ⟨149, true, (25367/200000)⟩, ⟨59, true, (28187/250000)⟩, ⟨138, true, (10589/100000)⟩, ⟨146, true, (76161/250000)⟩, ⟨124, true, (704419/1000000)⟩, ⟨35, true, (69759/100000)⟩, ⟨37, false, (323/500)⟩, ⟨27, false, (113503/200000)⟩, ⟨135, false, (54737/62500)⟩, ⟨349, false, (50509331583/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (23329/31250)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨58, false, (109437/125000)⟩, ⟨48, false, (374349/500000)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨13, false, (20490741213/31250000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨12, false, (39393119619/100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (63399/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨345, true, (7763/62500)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 23, 28, 32, 34, 35, 39, 40, 42, 45, 51, 60, 62, 67, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [36, 55, 62, 23, 63, 30, 21], ⟨167, true, (30843/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [14, 5, 20, 65, 33, 15], ⟨57, true, (33351/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [7, 1, 58, 59, 33, 8], ⟨247, true, (1449/10000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [8, 2, 59, 60, 69, 32, 10], ⟨378, true, (19109/200000)⟩⟩, ⟨.polynomial 45, [78, 8], ⟨35, true, (703657/1000000)⟩⟩, ⟨.polynomial 46, [79, 9], ⟨58, true, (703657/1000000)⟩⟩, ⟨.polynomial 47, [6, 62], ⟨124, true, (705887/1000000)⟩⟩, ⟨.polynomial 48, [88, 21, 32], ⟨25, true, (172453/500000)⟩⟩]
def state18 : List Endpoint := [⟨25, true, (172453/500000)⟩, ⟨124, true, (705887/1000000)⟩, ⟨58, true, (703657/1000000)⟩, ⟨35, true, (703657/1000000)⟩, ⟨378, true, (19109/200000)⟩, ⟨247, true, (1449/10000)⟩, ⟨57, true, (33351/250000)⟩, ⟨167, true, (30843/250000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 49, [89, 82, 8], ⟨27, true, (292037/1000000)⟩⟩, ⟨.polynomial 50, [88, 83, 28], ⟨37, true, (328881/1000000)⟩⟩, ⟨.polynomial 51, [87, 8, 70], ⟨45, true, (79851/250000)⟩⟩, ⟨.polynomial 52, [88, 13, 68], ⟨14, true, (327089/1000000)⟩⟩, ⟨.polynomial 53, [90, 85, 30], ⟨48, true, (24727/62500)⟩⟩, ⟨.polynomial 54, [90, 22, 68], ⟨49, true, (353667/1000000)⟩⟩, ⟨.polynomial 55, [88, 87, 30], ⟨78, true, (309447/1000000)⟩⟩, ⟨.polynomial 56, [26, 86, 79], ⟨235, true, (36769/100000)⟩⟩]
def state19 : List Endpoint := [⟨235, true, (36769/100000)⟩, ⟨78, true, (309447/1000000)⟩, ⟨49, true, (353667/1000000)⟩, ⟨48, true, (24727/62500)⟩, ⟨14, true, (327089/1000000)⟩, ⟨45, true, (79851/250000)⟩, ⟨37, true, (328881/1000000)⟩, ⟨27, true, (292037/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 57, [28, 86, 79], ⟨123, true, (152987/500000)⟩⟩, ⟨.polynomial 67, [14, 41, 72], ⟨249, true, (98431/250000)⟩⟩, ⟨.polynomial 58, [43, 88, 33], ⟨125, true, (383311/1000000)⟩⟩, ⟨.polynomial 59, [89, 88, 40], ⟨129, true, (321909/1000000)⟩⟩, ⟨.polynomial 60, [84, 82, 23], ⟨359, true, (300919/1000000)⟩⟩, ⟨.polynomial 68, [81, 77, 25], ⟨456, true, (289807/1000000)⟩⟩, ⟨.polynomial 61, [79, 78, 21], ⟨146, true, (77343/250000)⟩⟩, ⟨.polynomial 62, [79, 78, 31], ⟨469, true, (158997/500000)⟩⟩]
def state20 : List Endpoint := [⟨469, true, (158997/500000)⟩, ⟨146, true, (77343/250000)⟩, ⟨456, true, (289807/1000000)⟩, ⟨359, true, (300919/1000000)⟩, ⟨129, true, (321909/1000000)⟩, ⟨125, true, (383311/1000000)⟩, ⟨249, true, (98431/250000)⟩, ⟨123, true, (152987/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 1, [19, 99, 104, 52, 70], ⟨15, true, (115571/1000000)⟩⟩, ⟨.polynomial 2, [14, 98, 103, 19, 70], ⟨56, true, (3177/25000)⟩⟩, ⟨.polynomial 5, [19, 95, 8, 96, 63], ⟨246, true, (89813/500000)⟩⟩, ⟨.polynomial 6, [110, 53, 22, 99, 69], ⟨38, true, (24997/250000)⟩⟩, ⟨.polynomial 7, [11, 94, 100, 95, 71], ⟨138, true, (53221/500000)⟩⟩, ⟨.polynomial 10, [22, 85, 2, 86, 34], ⟨247, true, (145191/1000000)⟩⟩, ⟨.polynomial 12, [25, 84, 5, 9, 65], ⟨59, true, (11443/100000)⟩⟩, ⟨.polynomial 69, [26, 35, 5, 95, 44], ⟨57, true, (134597/1000000)⟩⟩]
def state21 : List Endpoint := [⟨57, true, (134597/1000000)⟩, ⟨59, true, (11443/100000)⟩, ⟨247, true, (145191/1000000)⟩, ⟨138, true, (53221/500000)⟩, ⟨38, true, (24997/250000)⟩, ⟨246, true, (89813/500000)⟩, ⟨56, true, (3177/25000)⟩, ⟨15, true, (115571/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 70, [16, 86, 13, 11, 67], ⟨259, true, (170749/1000000)⟩⟩, ⟨.polynomial 71, [16, 60, 13, 100, 73], ⟨139, true, (41339/200000)⟩⟩, ⟨.polynomial 14, [27, 88, 14, 95, 72], ⟨149, true, (25609/200000)⟩⟩, ⟨.polynomial 15, [7, 94, 29, 101, 80], ⟨358, true, (3993/40000)⟩⟩, ⟨.polynomial 21, [24, 107, 93, 28, 113, 17, 77], ⟨17, true, (35559/250000)⟩⟩, ⟨.polynomial 63, [115, 17, 13, 119, 23, 107, 77], ⟨69, true, (105819/1000000)⟩⟩, ⟨.polynomial 23, [33, 107, 17, 119, 7, 50, 84], ⟨256, true, (25561/200000)⟩⟩, ⟨.polynomial 24, [18, 30, 8, 50, 61, 110, 87], ⟨279, true, (20399/125000)⟩⟩]
def state22 : List Endpoint := [⟨279, true, (20399/125000)⟩, ⟨256, true, (25561/200000)⟩, ⟨69, true, (105819/1000000)⟩, ⟨17, true, (35559/250000)⟩, ⟨358, true, (3993/40000)⟩, ⟨149, true, (25609/200000)⟩, ⟨139, true, (41339/200000)⟩, ⟨259, true, (170749/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨279, true, (20399/125000)⟩, ⟨256, true, (25561/200000)⟩, ⟨69, true, (105819/1000000)⟩, ⟨17, true, (35559/250000)⟩, ⟨358, true, (3993/40000)⟩, ⟨149, true, (25609/200000)⟩, ⟨139, true, (41339/200000)⟩, ⟨259, true, (170749/1000000)⟩, ⟨57, true, (134597/1000000)⟩, ⟨59, true, (11443/100000)⟩, ⟨247, true, (145191/1000000)⟩, ⟨138, true, (53221/500000)⟩, ⟨38, true, (24997/250000)⟩, ⟨56, true, (3177/25000)⟩, ⟨15, true, (115571/1000000)⟩, ⟨469, true, (158997/500000)⟩, ⟨146, true, (77343/250000)⟩, ⟨456, true, (289807/1000000)⟩, ⟨359, true, (300919/1000000)⟩, ⟨129, true, (321909/1000000)⟩, ⟨123, true, (152987/500000)⟩, ⟨235, true, (36769/100000)⟩, ⟨78, true, (309447/1000000)⟩, ⟨49, true, (353667/1000000)⟩, ⟨48, true, (24727/62500)⟩, ⟨37, true, (328881/1000000)⟩, ⟨124, true, (705887/1000000)⟩, ⟨58, true, (703657/1000000)⟩, ⟨35, true, (703657/1000000)⟩, ⟨378, true, (19109/200000)⟩, ⟨267, true, (106037/1000000)⟩, ⟨127, true, (3507/10000)⟩, ⟨579, true, (114919/1000000)⟩, ⟨146, false, (567201/1000000)⟩, ⟨179, true, (16813/125000)⟩, ⟨237, true, (18169/100000)⟩, ⟨236, true, (59987/500000)⟩, ⟨478, true, (6097/50000)⟩, ⟨356, true, (374793/1000000)⟩, ⟨347, true, (113317/1000000)⟩, ⟨37, false, (323/500)⟩, ⟨27, false, (113503/200000)⟩, ⟨135, false, (54737/62500)⟩, ⟨349, false, (50509331583/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (23329/31250)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨58, false, (109437/125000)⟩, ⟨48, false, (374349/500000)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨13, false, (20490741213/31250000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨12, false, (39393119619/100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨345, true, (7763/62500)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 30, 33, 34, 35, 36, 40, 41, 43, 45, 50, 51, 52, 57, 60, 63, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 72, [61, 36, 19, 38, 7, 69, 45], ⟨369, true, (177623/1000000)⟩⟩, ⟨.polynomial 29, [27, 69, 6, 36, 20, 40, 47], ⟨137, true, (18117/125000)⟩⟩, ⟨.polynomial 65, [30, 39, 6, 85, 14, 69, 53], ⟨347, true, (119231/1000000)⟩⟩, ⟨.polynomial 30, [29, 35, 8, 80, 22, 70, 49], ⟨157, true, (142133/1000000)⟩⟩, ⟨.polynomial 66, [91, 6, 79], ⟨29, true, (291819/1000000)⟩⟩, ⟨.polynomial 36, [90, 7, 4], ⟨39, true, (188221/500000)⟩⟩, ⟨.polynomial 37, [89, 14, 73], ⟨45, true, (320597/1000000)⟩⟩, ⟨.polynomial 38, [90, 10, 71], ⟨14, true, (82059/250000)⟩⟩]
def state23 : List Endpoint := [⟨14, true, (82059/250000)⟩, ⟨45, true, (320597/1000000)⟩, ⟨39, true, (188221/500000)⟩, ⟨29, true, (291819/1000000)⟩, ⟨157, true, (142133/1000000)⟩, ⟨347, true, (119231/1000000)⟩, ⟨137, true, (18117/125000)⟩, ⟨369, true, (177623/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 42, [18, 8, 70], ⟨249, true, (401383/1000000)⟩⟩, ⟨.polynomial 73, [26, 42], ⟨145, true, (129123/1000000)⟩⟩, ⟨.polynomial 74, [0], ⟨134, false, (870877/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [52, 41, 91, 98, 92, 30, 45], ⟨169, true, (137313/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [68, 87, 14, 99, 40, 33, 30], ⟨356, true, (190681/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [69, 88, 15, 100, 38, 48, 81], ⟨367, true, (29919/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [69, 1, 27, 99, 38, 86, 80], ⟨468, true, (11239/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [70, 2, 28, 100, 42, 19], ⟨568, true, (320891/1000000)⟩⟩]
def state24 : List Endpoint := [⟨568, true, (320891/1000000)⟩, ⟨468, true, (11239/50000)⟩, ⟨367, true, (29919/200000)⟩, ⟨356, true, (190681/500000)⟩, ⟨169, true, (137313/1000000)⟩, ⟨134, false, (870877/1000000)⟩, ⟨145, true, (129123/1000000)⟩, ⟨249, true, (401383/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [71, 86, 24, 41, 40, 88, 82], ⟨478, true, (7821/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [71, 86, 99, 102, 39, 46, 76], ⟨678, true, (6203/50000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [58, 4, 98, 103, 32, 89, 14], ⟨156, true, (2077/12500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [59, 5, 99, 104, 28, 37, 51], ⟨569, true, (141347/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [72, 5, 99, 104, 13, 47], ⟨56, true, (31807/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [73, 6, 100, 105, 76, 95, 25], ⟨356, false, (63039/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [73, 6, 101, 1, 111, 43, 100], ⟨236, true, (122179/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [74, 83, 45, 31, 112, 44, 101], ⟨237, true, (19009/100000)⟩⟩]
def state25 : List Endpoint := [⟨237, true, (19009/100000)⟩, ⟨236, true, (122179/1000000)⟩, ⟨356, false, (63039/100000)⟩, ⟨56, true, (31807/250000)⟩, ⟨569, true, (141347/1000000)⟩, ⟨156, true, (2077/12500)⟩, ⟨678, true, (6203/50000)⟩, ⟨478, true, (7821/62500)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [73, 94, 101, 0, 43, 30, 85], ⟨179, true, (424/3125)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [73, 92, 102, 35, 20, 48, 34], ⟨79, true, (170583/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [74, 93, 103, 36, 101, 41, 6], ⟨679, true, (66749/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, true⟩, [74, 91, 58, 37, 85, 84], ⟨27, false, (141821/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [73, 9, 104, 29, 106, 32, 39], ⟨368, true, (95829/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [73, 17, 104, 105, 55, 20], ⟨246, true, (180877/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [74, 18, 105, 106, 77, 35], ⟨146, false, (567003/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [75, 19, 106, 107, 108, 27, 63], ⟨567, true, (52303/500000)⟩⟩]
def state26 : List Endpoint := [⟨567, true, (52303/500000)⟩, ⟨146, false, (567003/1000000)⟩, ⟨246, true, (180877/1000000)⟩, ⟨368, true, (95829/1000000)⟩, ⟨27, false, (141821/250000)⟩, ⟨679, true, (66749/500000)⟩, ⟨79, true, (170583/1000000)⟩, ⟨179, true, (424/3125)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨567, true, (52303/500000)⟩, ⟨146, false, (567003/1000000)⟩, ⟨246, true, (180877/1000000)⟩, ⟨368, true, (95829/1000000)⟩, ⟨27, false, (141821/250000)⟩, ⟨679, true, (66749/500000)⟩, ⟨79, true, (170583/1000000)⟩, ⟨179, true, (424/3125)⟩, ⟨237, true, (19009/100000)⟩, ⟨236, true, (122179/1000000)⟩, ⟨356, false, (63039/100000)⟩, ⟨56, true, (31807/250000)⟩, ⟨156, true, (2077/12500)⟩, ⟨678, true, (6203/50000)⟩, ⟨478, true, (7821/62500)⟩, ⟨468, true, (11239/50000)⟩, ⟨367, true, (29919/200000)⟩, ⟨356, true, (190681/500000)⟩, ⟨169, true, (137313/1000000)⟩, ⟨134, false, (870877/1000000)⟩, ⟨145, true, (129123/1000000)⟩, ⟨14, true, (82059/250000)⟩, ⟨39, true, (188221/500000)⟩, ⟨347, true, (119231/1000000)⟩, ⟨137, true, (18117/125000)⟩, ⟨279, true, (20399/125000)⟩, ⟨256, true, (25561/200000)⟩, ⟨358, true, (3993/40000)⟩, ⟨149, true, (25609/200000)⟩, ⟨59, true, (11443/100000)⟩, ⟨138, true, (53221/500000)⟩, ⟨146, true, (77343/250000)⟩, ⟨359, true, (300919/1000000)⟩, ⟨129, true, (321909/1000000)⟩, ⟨123, true, (152987/500000)⟩, ⟨124, true, (705887/1000000)⟩, ⟨35, true, (703657/1000000)⟩, ⟨37, false, (323/500)⟩, ⟨135, false, (54737/62500)⟩, ⟨349, false, (50509331583/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (23329/31250)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨58, false, (109437/125000)⟩, ⟨48, false, (374349/500000)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨13, false, (20490741213/31250000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨12, false, (39393119619/100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨345, true, (7763/62500)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 26, 29, 30, 32, 33, 36, 37, 41, 43, 48, 50, 51, 52, 58, 60, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [19, 60, 24, 23, 32, 61, 57], ⟨579, true, (115203/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [40, 59, 65, 24, 35, 36, 34], ⟨127, true, (177173/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [41, 60, 66, 25, 11, 4, 73], ⟨267, true, (10647/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [42, 61, 67, 26, 68, 34, 21], ⟨167, true, (124437/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [14, 4, 20, 70, 40, 15], ⟨57, true, (135533/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 1, 64, 65, 40, 7], ⟨247, true, (145447/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [7, 2, 65, 66, 74, 36, 9], ⟨378, true, (23917/250000)⟩⟩, ⟨.polynomial 45, [83, 7], ⟨35, true, (88057/125000)⟩⟩]
def state27 : List Endpoint := [⟨35, true, (88057/125000)⟩, ⟨378, true, (23917/250000)⟩, ⟨247, true, (145447/1000000)⟩, ⟨57, true, (135533/1000000)⟩, ⟨167, true, (124437/1000000)⟩, ⟨267, true, (10647/100000)⟩, ⟨127, true, (177173/500000)⟩, ⟨579, true, (115203/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 46, [84, 8], ⟨58, true, (88057/125000)⟩⟩, ⟨.polynomial 47, [6, 68], ⟨124, true, (8829/12500)⟩⟩, ⟨.polynomial 48, [93, 21, 36], ⟨25, true, (348033/1000000)⟩⟩, ⟨.polynomial 49, [94, 87, 8], ⟨27, true, (29247/100000)⟩⟩, ⟨.polynomial 50, [93, 88, 28], ⟨37, true, (67119/200000)⟩⟩, ⟨.polynomial 51, [92, 8, 76], ⟨45, true, (321533/1000000)⟩⟩, ⟨.polynomial 53, [94, 89, 29], ⟨48, true, (20539/50000)⟩⟩, ⟨.polynomial 54, [94, 21, 73], ⟨49, true, (356583/1000000)⟩⟩]
def state28 : List Endpoint := [⟨49, true, (356583/1000000)⟩, ⟨48, true, (20539/50000)⟩, ⟨45, true, (321533/1000000)⟩, ⟨37, true, (67119/200000)⟩, ⟨27, true, (29247/100000)⟩, ⟨25, true, (348033/1000000)⟩, ⟨124, true, (8829/12500)⟩, ⟨58, true, (88057/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 55, [92, 91, 29], ⟨78, true, (15503/50000)⟩⟩, ⟨.polynomial 56, [25, 90, 83], ⟨235, true, (37609/100000)⟩⟩, ⟨.polynomial 57, [27, 90, 83], ⟨123, true, (308179/1000000)⟩⟩, ⟨.polynomial 67, [13, 44, 77], ⟨249, true, (401639/1000000)⟩⟩, ⟨.polynomial 58, [46, 92, 32], ⟨125, true, (77393/200000)⟩⟩, ⟨.polynomial 59, [93, 92, 39], ⟨129, true, (323313/1000000)⟩⟩, ⟨.polynomial 60, [88, 86, 21], ⟨359, true, (301203/1000000)⟩⟩, ⟨.polynomial 68, [86, 82, 23], ⟨456, true, (145303/500000)⟩⟩]
def state29 : List Endpoint := [⟨456, true, (145303/500000)⟩, ⟨359, true, (301203/1000000)⟩, ⟨129, true, (323313/1000000)⟩, ⟨125, true, (77393/200000)⟩, ⟨249, true, (401639/1000000)⟩, ⟨123, true, (308179/1000000)⟩, ⟨235, true, (37609/100000)⟩, ⟨78, true, (15503/50000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 61, [84, 83, 20], ⟨146, true, (310437/1000000)⟩⟩, ⟨.polynomial 62, [84, 83, 30], ⟨469, true, (159749/500000)⟩⟩, ⟨.polynomial 1, [18, 103, 108, 55, 75], ⟨15, true, (116219/1000000)⟩⟩, ⟨.polynomial 2, [13, 102, 107, 18, 75], ⟨56, true, (127443/1000000)⟩⟩, ⟨.polynomial 5, [18, 99, 8, 100, 68], ⟨246, true, (180989/1000000)⟩⟩, ⟨.polynomial 6, [114, 56, 21, 103, 74], ⟨38, true, (50097/500000)⟩⟩, ⟨.polynomial 7, [11, 98, 104, 99, 76], ⟨138, true, (106757/1000000)⟩⟩, ⟨.polynomial 10, [21, 90, 2, 91, 32], ⟨247, true, (2274/15625)⟩⟩]
def state30 : List Endpoint := [⟨247, true, (2274/15625)⟩, ⟨138, true, (106757/1000000)⟩, ⟨38, true, (50097/500000)⟩, ⟨246, true, (180989/1000000)⟩, ⟨56, true, (127443/1000000)⟩, ⟨15, true, (116219/1000000)⟩, ⟨469, true, (159749/500000)⟩, ⟨146, true, (310437/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 12, [24, 89, 5, 9, 70], ⟨59, true, (14347/125000)⟩⟩, ⟨.polynomial 69, [25, 33, 5, 99, 43], ⟨57, true, (135697/1000000)⟩⟩, ⟨.polynomial 70, [16, 91, 13, 11, 72], ⟨259, true, (86511/500000)⟩⟩, ⟨.polynomial 71, [16, 63, 13, 104, 78], ⟨139, true, (4163/20000)⟩⟩, ⟨.polynomial 14, [26, 93, 14, 56, 77], ⟨149, true, (32303/250000)⟩⟩, ⟨.polynomial 15, [7, 99, 28, 105, 85], ⟨358, true, (1999/20000)⟩⟩, ⟨.polynomial 21, [59, 111, 98, 27, 117, 17, 82], ⟨17, true, (28661/200000)⟩⟩, ⟨.polynomial 63, [119, 17, 13, 123, 23, 111, 82], ⟨69, true, (2661/25000)⟩⟩]
def state31 : List Endpoint := [⟨69, true, (2661/25000)⟩, ⟨17, true, (28661/200000)⟩, ⟨358, true, (1999/20000)⟩, ⟨149, true, (32303/250000)⟩, ⟨139, true, (4163/20000)⟩, ⟨259, true, (86511/500000)⟩, ⟨57, true, (135697/1000000)⟩, ⟨59, true, (14347/125000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨69, true, (2661/25000)⟩, ⟨17, true, (28661/200000)⟩, ⟨358, true, (1999/20000)⟩, ⟨149, true, (32303/250000)⟩, ⟨139, true, (4163/20000)⟩, ⟨259, true, (86511/500000)⟩, ⟨57, true, (135697/1000000)⟩, ⟨59, true, (14347/125000)⟩, ⟨247, true, (2274/15625)⟩, ⟨138, true, (106757/1000000)⟩, ⟨38, true, (50097/500000)⟩, ⟨56, true, (127443/1000000)⟩, ⟨15, true, (116219/1000000)⟩, ⟨469, true, (159749/500000)⟩, ⟨146, true, (310437/1000000)⟩, ⟨456, true, (145303/500000)⟩, ⟨359, true, (301203/1000000)⟩, ⟨129, true, (323313/1000000)⟩, ⟨123, true, (308179/1000000)⟩, ⟨235, true, (37609/100000)⟩, ⟨78, true, (15503/50000)⟩, ⟨49, true, (356583/1000000)⟩, ⟨48, true, (20539/50000)⟩, ⟨37, true, (67119/200000)⟩, ⟨27, true, (29247/100000)⟩, ⟨124, true, (8829/12500)⟩, ⟨58, true, (88057/125000)⟩, ⟨35, true, (88057/125000)⟩, ⟨378, true, (23917/250000)⟩, ⟨267, true, (10647/100000)⟩, ⟨127, true, (177173/500000)⟩, ⟨579, true, (115203/1000000)⟩, ⟨146, false, (567003/1000000)⟩, ⟨27, false, (141821/250000)⟩, ⟨179, true, (424/3125)⟩, ⟨237, true, (19009/100000)⟩, ⟨236, true, (122179/1000000)⟩, ⟨478, true, (7821/62500)⟩, ⟨356, true, (190681/500000)⟩, ⟨39, true, (188221/500000)⟩, ⟨347, true, (119231/1000000)⟩, ⟨37, false, (323/500)⟩, ⟨135, false, (54737/62500)⟩, ⟨349, false, (50509331583/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (23329/31250)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨58, false, (109437/125000)⟩, ⟨48, false, (374349/500000)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨13, false, (20490741213/31250000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨12, false, (39393119619/100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨345, true, (7763/62500)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 27, 28, 30, 31, 32, 33, 37, 38, 39, 41, 44, 47, 48, 49, 54, 57, 62, 63, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 23, [27, 75, 16, 87, 7, 36, 53], ⟨256, true, (128277/1000000)⟩⟩, ⟨.polynomial 24, [17, 25, 8, 36, 40, 78, 56], ⟨279, true, (5171/31250)⟩⟩, ⟨.polynomial 72, [63, 38, 19, 40, 7, 71, 47], ⟨369, true, (181311/1000000)⟩⟩, ⟨.polynomial 29, [28, 71, 6, 38, 20, 43, 49], ⟨137, true, (37219/250000)⟩⟩, ⟨.polynomial 65, [31, 41, 6, 87, 14, 71, 55], ⟨347, true, (121949/1000000)⟩⟩, ⟨.polynomial 30, [30, 36, 8, 82, 22, 72, 51], ⟨157, true, (142699/1000000)⟩⟩, ⟨.polynomial 66, [93, 6, 81], ⟨29, true, (7311/25000)⟩⟩, ⟨.polynomial 36, [92, 7, 4], ⟨39, true, (380751/1000000)⟩⟩]
def state32 : List Endpoint := [⟨39, true, (380751/1000000)⟩, ⟨29, true, (7311/25000)⟩, ⟨157, true, (142699/1000000)⟩, ⟨347, true, (121949/1000000)⟩, ⟨137, true, (37219/250000)⟩, ⟨369, true, (181311/1000000)⟩, ⟨279, true, (5171/31250)⟩, ⟨256, true, (128277/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 37, [91, 14, 75], ⟨45, true, (321697/1000000)⟩⟩, ⟨.polynomial 38, [92, 10, 73], ⟨14, true, (65861/200000)⟩⟩, ⟨.polynomial 42, [18, 8, 72], ⟨249, true, (50501/125000)⟩⟩, ⟨.polynomial 73, [26, 43], ⟨145, true, (2024/15625)⟩⟩, ⟨.polynomial 74, [0], ⟨134, false, (13601/15625)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [46, 42, 93, 100, 94, 30, 47], ⟨169, true, (68877/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [70, 89, 14, 101, 41, 33, 30], ⟨356, true, (383369/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [71, 90, 15, 102, 38, 50, 83], ⟨367, true, (152439/1000000)⟩⟩]
def state33 : List Endpoint := [⟨367, true, (152439/1000000)⟩, ⟨356, true, (383369/1000000)⟩, ⟨169, true, (68877/500000)⟩, ⟨134, false, (13601/15625)⟩, ⟨145, true, (2024/15625)⟩, ⟨249, true, (50501/125000)⟩, ⟨14, true, (65861/200000)⟩, ⟨45, true, (321697/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [71, 1, 27, 101, 38, 88, 82], ⟨468, true, (29013/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [72, 2, 28, 102, 43, 19], ⟨568, true, (10091/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [73, 88, 24, 41, 40, 90, 84], ⟨478, true, (15843/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [73, 88, 101, 104, 39, 47, 78], ⟨678, true, (31041/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [61, 4, 100, 105, 32, 91, 14], ⟨156, true, (166703/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [62, 5, 101, 106, 28, 37, 52], ⟨569, true, (35419/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [74, 5, 101, 106, 13, 48], ⟨56, true, (15933/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [75, 6, 102, 107, 78, 97, 25], ⟨356, false, (315187/500000)⟩⟩]
def state34 : List Endpoint := [⟨356, false, (315187/500000)⟩, ⟨56, true, (15933/125000)⟩, ⟨569, true, (35419/250000)⟩, ⟨156, true, (166703/1000000)⟩, ⟨678, true, (31041/250000)⟩, ⟨478, true, (15843/125000)⟩, ⟨568, true, (10091/31250)⟩, ⟨468, true, (29013/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [75, 6, 103, 1, 113, 43, 102], ⟨236, true, (123071/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [76, 85, 45, 31, 114, 44, 103], ⟨237, true, (193257/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [75, 96, 103, 0, 43, 30, 87], ⟨179, true, (34009/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [75, 94, 104, 35, 20, 48, 34], ⟨79, true, (171313/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [76, 95, 105, 36, 103, 41, 6], ⟨679, true, (66897/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, true⟩, [76, 93, 59, 37, 87, 86], ⟨27, false, (567167/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,1, true⟩, [77, 94, 60, 38, 118, 20], ⟨17, true, (143537/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [76, 10, 107, 30, 109, 33, 40], ⟨368, true, (95899/1000000)⟩⟩]
def state35 : List Endpoint := [⟨368, true, (95899/1000000)⟩, ⟨17, true, (143537/1000000)⟩, ⟨27, false, (567167/1000000)⟩, ⟨679, true, (66897/500000)⟩, ⟨79, true, (171313/1000000)⟩, ⟨179, true, (34009/250000)⟩, ⟨237, true, (193257/1000000)⟩, ⟨236, true, (123071/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨368, true, (95899/1000000)⟩, ⟨17, true, (143537/1000000)⟩, ⟨27, false, (567167/1000000)⟩, ⟨679, true, (66897/500000)⟩, ⟨79, true, (171313/1000000)⟩, ⟨179, true, (34009/250000)⟩, ⟨237, true, (193257/1000000)⟩, ⟨236, true, (123071/1000000)⟩, ⟨356, false, (315187/500000)⟩, ⟨56, true, (15933/125000)⟩, ⟨156, true, (166703/1000000)⟩, ⟨678, true, (31041/250000)⟩, ⟨478, true, (15843/125000)⟩, ⟨468, true, (29013/125000)⟩, ⟨367, true, (152439/1000000)⟩, ⟨356, true, (383369/1000000)⟩, ⟨169, true, (68877/500000)⟩, ⟨134, false, (13601/15625)⟩, ⟨145, true, (2024/15625)⟩, ⟨249, true, (50501/125000)⟩, ⟨39, true, (380751/1000000)⟩, ⟨157, true, (142699/1000000)⟩, ⟨347, true, (121949/1000000)⟩, ⟨137, true, (37219/250000)⟩, ⟨279, true, (5171/31250)⟩, ⟨256, true, (128277/1000000)⟩, ⟨358, true, (1999/20000)⟩, ⟨149, true, (32303/250000)⟩, ⟨59, true, (14347/125000)⟩, ⟨138, true, (106757/1000000)⟩, ⟨146, true, (310437/1000000)⟩, ⟨359, true, (301203/1000000)⟩, ⟨129, true, (323313/1000000)⟩, ⟨123, true, (308179/1000000)⟩, ⟨124, true, (8829/12500)⟩, ⟨35, true, (88057/125000)⟩, ⟨579, true, (115203/1000000)⟩, ⟨37, false, (323/500)⟩, ⟨135, false, (54737/62500)⟩, ⟨349, false, (50509331583/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (23329/31250)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨58, false, (109437/125000)⟩, ⟨48, false, (374349/500000)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨13, false, (20490741213/31250000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨12, false, (39393119619/100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨345, true, (7763/62500)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 24, 26, 27, 28, 30, 31, 34, 35, 39, 41, 46, 48, 49, 50, 57, 59, 63, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [40, 16, 71, 72, 34, 19], ⟨246, true, (2834/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [41, 17, 72, 73, 44, 28], ⟨146, false, (566813/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [42, 18, 73, 74, 75, 23, 38], ⟨567, true, (20949/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [20, 63, 26, 25, 34, 64, 60], ⟨579, true, (28811/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [43, 62, 68, 26, 37, 38, 36], ⟨127, true, (356279/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [44, 63, 69, 27, 12, 4, 76], ⟨267, true, (10663/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [45, 64, 70, 28, 71, 36, 22], ⟨167, true, (4991/40000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [15, 4, 21, 73, 42, 16], ⟨57, true, (135859/1000000)⟩⟩]
def state36 : List Endpoint := [⟨57, true, (135859/1000000)⟩, ⟨167, true, (4991/40000)⟩, ⟨267, true, (10663/100000)⟩, ⟨127, true, (356279/1000000)⟩, ⟨579, true, (28811/250000)⟩, ⟨567, true, (20949/200000)⟩, ⟨146, false, (566813/1000000)⟩, ⟨246, true, (2834/15625)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 1, 67, 68, 42, 7], ⟨247, true, (9103/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [7, 2, 68, 69, 77, 38, 9], ⟨378, true, (23933/250000)⟩⟩, ⟨.polynomial 45, [86, 7], ⟨35, true, (140919/200000)⟩⟩, ⟨.polynomial 46, [87, 8], ⟨58, true, (140919/200000)⟩⟩, ⟨.polynomial 47, [6, 71], ⟨124, true, (8831/12500)⟩⟩, ⟨.polynomial 49, [96, 89, 7], ⟨27, true, (29263/100000)⟩⟩, ⟨.polynomial 50, [95, 90, 28], ⟨37, true, (338439/1000000)⟩⟩, ⟨.polynomial 51, [94, 7, 78], ⟨45, true, (321859/1000000)⟩⟩]
def state37 : List Endpoint := [⟨45, true, (321859/1000000)⟩, ⟨37, true, (338439/1000000)⟩, ⟨27, true, (29263/100000)⟩, ⟨124, true, (8831/12500)⟩, ⟨58, true, (140919/200000)⟩, ⟨35, true, (140919/200000)⟩, ⟨378, true, (23933/250000)⟩, ⟨247, true, (9103/62500)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 52, [95, 17, 76], ⟨14, true, (329537/1000000)⟩⟩, ⟨.polynomial 53, [97, 92, 30], ⟨48, true, (52263/125000)⟩⟩, ⟨.polynomial 54, [97, 22, 76], ⟨49, true, (357313/1000000)⟩⟩, ⟨.polynomial 55, [95, 94, 30], ⟨78, true, (77541/250000)⟩⟩, ⟨.polynomial 56, [26, 93, 86], ⟨235, true, (379257/1000000)⟩⟩, ⟨.polynomial 57, [28, 93, 86], ⟨123, true, (309071/1000000)⟩⟩, ⟨.polynomial 67, [13, 46, 80], ⟨249, true, (10103/25000)⟩⟩, ⟨.polynomial 58, [48, 95, 33], ⟨125, true, (19399/50000)⟩⟩]
def state38 : List Endpoint := [⟨125, true, (19399/50000)⟩, ⟨249, true, (10103/25000)⟩, ⟨123, true, (309071/1000000)⟩, ⟨235, true, (379257/1000000)⟩, ⟨78, true, (77541/250000)⟩, ⟨49, true, (357313/1000000)⟩, ⟨48, true, (52263/125000)⟩, ⟨14, true, (329537/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 59, [96, 95, 40], ⟨129, true, (161877/500000)⟩⟩, ⟨.polynomial 60, [91, 89, 21], ⟨359, true, (75311/250000)⟩⟩, ⟨.polynomial 68, [89, 85, 23], ⟨456, true, (58149/200000)⟩⟩, ⟨.polynomial 61, [87, 86, 20], ⟨146, true, (12431/40000)⟩⟩, ⟨.polynomial 62, [87, 86, 31], ⟨469, true, (159897/500000)⟩⟩, ⟨.polynomial 1, [18, 106, 111, 57, 78], ⟨15, true, (2327/20000)⟩⟩, ⟨.polynomial 2, [14, 105, 110, 18, 78], ⟨56, true, (127501/1000000)⟩⟩, ⟨.polynomial 5, [18, 102, 8, 103, 71], ⟨246, true, (181421/1000000)⟩⟩]
def state39 : List Endpoint := [⟨246, true, (181421/1000000)⟩, ⟨56, true, (127501/1000000)⟩, ⟨15, true, (2327/20000)⟩, ⟨469, true, (159897/500000)⟩, ⟨146, true, (12431/40000)⟩, ⟨456, true, (58149/200000)⟩, ⟨359, true, (75311/250000)⟩, ⟨129, true, (161877/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 6, [117, 58, 21, 106, 77], ⟨38, true, (100227/1000000)⟩⟩, ⟨.polynomial 7, [11, 101, 107, 102, 79], ⟨138, true, (26721/250000)⟩⟩, ⟨.polynomial 10, [21, 93, 2, 94, 32], ⟨247, true, (72841/500000)⟩⟩, ⟨.polynomial 12, [24, 92, 5, 9, 73], ⟨59, true, (114841/1000000)⟩⟩, ⟨.polynomial 69, [25, 33, 5, 102, 44], ⟨57, true, (8493/62500)⟩⟩, ⟨.polynomial 70, [16, 94, 13, 11, 75], ⟨259, true, (6949/40000)⟩⟩, ⟨.polynomial 75, [122, 98, 21, 33, 81], ⟨17, true, (3609/25000)⟩⟩, ⟨.polynomial 71, [17, 66, 14, 108, 82], ⟨139, true, (52229/250000)⟩⟩]
def state40 : List Endpoint := [⟨139, true, (52229/250000)⟩, ⟨17, true, (3609/25000)⟩, ⟨259, true, (6949/40000)⟩, ⟨57, true, (8493/62500)⟩, ⟨59, true, (114841/1000000)⟩, ⟨247, true, (72841/500000)⟩, ⟨138, true, (26721/250000)⟩, ⟨38, true, (100227/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨139, true, (52229/250000)⟩, ⟨17, true, (3609/25000)⟩, ⟨259, true, (6949/40000)⟩, ⟨57, true, (8493/62500)⟩, ⟨59, true, (114841/1000000)⟩, ⟨247, true, (72841/500000)⟩, ⟨138, true, (26721/250000)⟩, ⟨38, true, (100227/1000000)⟩, ⟨56, true, (127501/1000000)⟩, ⟨15, true, (2327/20000)⟩, ⟨469, true, (159897/500000)⟩, ⟨146, true, (12431/40000)⟩, ⟨456, true, (58149/200000)⟩, ⟨359, true, (75311/250000)⟩, ⟨129, true, (161877/500000)⟩, ⟨123, true, (309071/1000000)⟩, ⟨235, true, (379257/1000000)⟩, ⟨78, true, (77541/250000)⟩, ⟨49, true, (357313/1000000)⟩, ⟨48, true, (52263/125000)⟩, ⟨37, true, (338439/1000000)⟩, ⟨27, true, (29263/100000)⟩, ⟨124, true, (8831/12500)⟩, ⟨58, true, (140919/200000)⟩, ⟨35, true, (140919/200000)⟩, ⟨378, true, (23933/250000)⟩, ⟨267, true, (10663/100000)⟩, ⟨127, true, (356279/1000000)⟩, ⟨579, true, (28811/250000)⟩, ⟨146, false, (566813/1000000)⟩, ⟨27, false, (567167/1000000)⟩, ⟨179, true, (34009/250000)⟩, ⟨237, true, (193257/1000000)⟩, ⟨236, true, (123071/1000000)⟩, ⟨478, true, (15843/125000)⟩, ⟨356, true, (383369/1000000)⟩, ⟨145, true, (2024/15625)⟩, ⟨39, true, (380751/1000000)⟩, ⟨347, true, (121949/1000000)⟩, ⟨37, false, (323/500)⟩, ⟨135, false, (54737/62500)⟩, ⟨349, false, (50509331583/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (23329/31250)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨58, false, (109437/125000)⟩, ⟨48, false, (374349/500000)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨13, false, (20490741213/31250000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨12, false, (39393119619/100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨345, true, (7763/62500)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29, 30, 34, 35, 36, 38, 42, 45, 46, 47, 52, 55, 58, 60, 62, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 14, [22, 59, 14, 36, 43], ⟨149, true, (129459/1000000)⟩⟩, ⟨.polynomial 15, [8, 65, 24, 71, 51], ⟨358, true, (99971/1000000)⟩⟩, ⟨.polynomial 63, [84, 16, 12, 88, 20, 76, 47], ⟨69, true, (26649/250000)⟩⟩, ⟨.polynomial 23, [27, 76, 16, 88, 7, 36, 54], ⟨256, true, (32107/250000)⟩⟩, ⟨.polynomial 24, [17, 25, 8, 36, 41, 79, 57], ⟨279, true, (41607/250000)⟩⟩, ⟨.polynomial 72, [64, 38, 19, 40, 7, 72, 48], ⟨369, true, (182473/1000000)⟩⟩, ⟨.polynomial 29, [28, 72, 5, 38, 20, 44, 50], ⟨137, true, (150499/1000000)⟩⟩, ⟨.polynomial 65, [31, 41, 5, 88, 14, 72, 56], ⟨347, true, (123269/1000000)⟩⟩]
def state41 : List Endpoint := [⟨347, true, (123269/1000000)⟩, ⟨137, true, (150499/1000000)⟩, ⟨369, true, (182473/1000000)⟩, ⟨279, true, (41607/250000)⟩, ⟨256, true, (32107/250000)⟩, ⟨69, true, (26649/250000)⟩, ⟨358, true, (99971/1000000)⟩, ⟨149, true, (129459/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 30, [30, 36, 7, 83, 22, 73, 52], ⟨157, true, (35707/250000)⟩⟩, ⟨.polynomial 66, [94, 6, 82], ⟨29, true, (73149/250000)⟩⟩, ⟨.polynomial 36, [93, 7, 4], ⟨39, true, (382069/1000000)⟩⟩, ⟨.polynomial 37, [92, 14, 76], ⟨45, true, (10059/31250)⟩⟩, ⟨.polynomial 38, [93, 13, 74], ⟨14, true, (8259/25000)⟩⟩, ⟨.polynomial 42, [18, 8, 73], ⟨249, true, (40511/100000)⟩⟩, ⟨.polynomial 73, [26, 43], ⟨145, true, (32413/250000)⟩⟩, ⟨.polynomial 74, [0], ⟨134, false, (217587/250000)⟩⟩]
def state42 : List Endpoint := [⟨134, false, (217587/250000)⟩, ⟨145, true, (32413/250000)⟩, ⟨249, true, (40511/100000)⟩, ⟨14, true, (8259/25000)⟩, ⟨45, true, (10059/31250)⟩, ⟨39, true, (382069/1000000)⟩, ⟨29, true, (73149/250000)⟩, ⟨157, true, (35707/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [46, 42, 94, 101, 95, 30, 47], ⟨169, true, (68947/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [71, 90, 14, 102, 41, 33, 30], ⟨356, true, (384049/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [72, 91, 15, 103, 38, 50, 84], ⟨367, true, (76777/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [72, 1, 27, 102, 38, 89, 83], ⟨468, true, (235563/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [73, 2, 28, 103, 43, 18], ⟨568, true, (32353/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [74, 89, 24, 41, 40, 91, 85], ⟨478, true, (63761/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [74, 89, 102, 105, 39, 47, 79], ⟨678, true, (31047/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [62, 4, 101, 106, 32, 92, 14], ⟨156, true, (83407/500000)⟩⟩]
def state43 : List Endpoint := [⟨156, true, (83407/500000)⟩, ⟨678, true, (31047/250000)⟩, ⟨478, true, (63761/500000)⟩, ⟨568, true, (32353/100000)⟩, ⟨468, true, (235563/1000000)⟩, ⟨367, true, (76777/500000)⟩, ⟨356, true, (384049/1000000)⟩, ⟨169, true, (68947/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [63, 5, 102, 107, 28, 37, 52], ⟨569, true, (70867/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [75, 5, 102, 107, 13, 48], ⟨56, true, (25501/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [76, 6, 103, 108, 79, 98, 24], ⟨356, false, (157593/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [76, 6, 104, 1, 114, 43, 103], ⟨236, true, (123407/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [77, 86, 45, 31, 115, 44, 104], ⟨237, true, (48603/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [76, 97, 104, 0, 43, 29, 88], ⟨179, true, (136187/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [76, 95, 105, 35, 20, 48, 34], ⟨79, true, (4287/25000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [77, 96, 106, 36, 104, 41, 6], ⟨679, true, (133857/1000000)⟩⟩]
def state44 : List Endpoint := [⟨679, true, (133857/1000000)⟩, ⟨79, true, (4287/25000)⟩, ⟨179, true, (136187/1000000)⟩, ⟨237, true, (48603/250000)⟩, ⟨236, true, (123407/1000000)⟩, ⟨356, false, (157593/250000)⟩, ⟨56, true, (25501/200000)⟩, ⟨569, true, (70867/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨679, true, (133857/1000000)⟩, ⟨79, true, (4287/25000)⟩, ⟨179, true, (136187/1000000)⟩, ⟨237, true, (48603/250000)⟩, ⟨236, true, (123407/1000000)⟩, ⟨356, false, (157593/250000)⟩, ⟨56, true, (25501/200000)⟩, ⟨156, true, (83407/500000)⟩, ⟨678, true, (31047/250000)⟩, ⟨478, true, (63761/500000)⟩, ⟨468, true, (235563/1000000)⟩, ⟨367, true, (76777/500000)⟩, ⟨356, true, (384049/1000000)⟩, ⟨169, true, (68947/500000)⟩, ⟨134, false, (217587/250000)⟩, ⟨145, true, (32413/250000)⟩, ⟨249, true, (40511/100000)⟩, ⟨14, true, (8259/25000)⟩, ⟨39, true, (382069/1000000)⟩, ⟨157, true, (35707/250000)⟩, ⟨347, true, (123269/1000000)⟩, ⟨137, true, (150499/1000000)⟩, ⟨279, true, (41607/250000)⟩, ⟨256, true, (32107/250000)⟩, ⟨358, true, (99971/1000000)⟩, ⟨149, true, (129459/1000000)⟩, ⟨59, true, (114841/1000000)⟩, ⟨247, true, (72841/500000)⟩, ⟨138, true, (26721/250000)⟩, ⟨146, true, (12431/40000)⟩, ⟨359, true, (75311/250000)⟩, ⟨129, true, (161877/500000)⟩, ⟨123, true, (309071/1000000)⟩, ⟨124, true, (8831/12500)⟩, ⟨35, true, (140919/200000)⟩, ⟨127, true, (356279/1000000)⟩, ⟨579, true, (28811/250000)⟩, ⟨37, false, (323/500)⟩, ⟨135, false, (54737/62500)⟩, ⟨349, false, (50509331583/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (23329/31250)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨58, false, (109437/125000)⟩, ⟨48, false, (374349/500000)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨13, false, (20490741213/31250000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨12, false, (39393119619/100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨345, true, (7763/62500)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 27, 28, 30, 31, 36, 37, 38, 43, 45, 46, 47, 54, 56, 59, 60, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 0,2, true⟩, [43, 60, 35, 27, 54, 53], ⟨27, false, (567117/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,1, true⟩, [44, 61, 36, 28, 85, 18], ⟨17, true, (18087/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [43, 9, 74, 25, 76, 26, 30], ⟨368, true, (23981/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [43, 16, 74, 75, 36, 19], ⟨246, true, (181583/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [44, 17, 75, 76, 47, 29], ⟨146, false, (141693/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [45, 18, 76, 77, 78, 24, 41], ⟨567, true, (104773/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [20, 66, 27, 26, 36, 67, 63], ⟨579, true, (115251/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [46, 65, 71, 27, 39, 40, 38], ⟨127, true, (357043/1000000)⟩⟩]
def state45 : List Endpoint := [⟨127, true, (357043/1000000)⟩, ⟨579, true, (115251/1000000)⟩, ⟨567, true, (104773/1000000)⟩, ⟨146, false, (141693/250000)⟩, ⟨246, true, (181583/1000000)⟩, ⟨368, true, (23981/250000)⟩, ⟨17, true, (18087/125000)⟩, ⟨27, false, (567117/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [47, 66, 72, 28, 12, 4, 79], ⟨267, true, (106693/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [48, 67, 73, 29, 74, 38, 22], ⟨167, true, (31227/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [15, 4, 21, 76, 44, 16], ⟨57, true, (1699/12500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 1, 70, 71, 44, 7], ⟨247, true, (145719/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [7, 2, 71, 72, 80, 40, 9], ⟨378, true, (95757/1000000)⟩⟩, ⟨.polynomial 45, [89, 7], ⟨35, true, (704623/1000000)⟩⟩, ⟨.polynomial 46, [90, 8], ⟨58, true, (704623/1000000)⟩⟩, ⟨.polynomial 47, [6, 74], ⟨124, true, (706543/1000000)⟩⟩]
def state46 : List Endpoint := [⟨124, true, (706543/1000000)⟩, ⟨58, true, (704623/1000000)⟩, ⟨35, true, (704623/1000000)⟩, ⟨378, true, (95757/1000000)⟩, ⟨247, true, (145719/1000000)⟩, ⟨57, true, (1699/12500)⟩, ⟨167, true, (31227/250000)⟩, ⟨267, true, (106693/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 49, [99, 92, 7], ⟨27, true, (292693/1000000)⟩⟩, ⟨.polynomial 50, [98, 93, 28], ⟨37, true, (169777/500000)⟩⟩, ⟨.polynomial 51, [97, 7, 81], ⟨45, true, (1006/3125)⟩⟩, ⟨.polynomial 52, [98, 17, 79], ⟨14, true, (41337/125000)⟩⟩, ⟨.polynomial 53, [100, 95, 30], ⟨48, true, (421563/1000000)⟩⟩, ⟨.polynomial 54, [100, 22, 79], ⟨49, true, (8937/25000)⟩⟩, ⟨.polynomial 55, [98, 97, 30], ⟨78, true, (77547/250000)⟩⟩, ⟨.polynomial 56, [26, 96, 89], ⟨235, true, (95103/250000)⟩⟩]
def state47 : List Endpoint := [⟨235, true, (95103/250000)⟩, ⟨78, true, (77547/250000)⟩, ⟨49, true, (8937/25000)⟩, ⟨48, true, (421563/1000000)⟩, ⟨14, true, (41337/125000)⟩, ⟨45, true, (1006/3125)⟩, ⟨37, true, (169777/500000)⟩, ⟨27, true, (292693/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 57, [28, 96, 89], ⟨123, true, (309407/1000000)⟩⟩, ⟨.polynomial 67, [13, 47, 83], ⟨249, true, (405147/1000000)⟩⟩, ⟨.polynomial 58, [49, 98, 33], ⟨125, true, (194121/500000)⟩⟩, ⟨.polynomial 59, [99, 98, 40], ⟨129, true, (161947/500000)⟩⟩, ⟨.polynomial 60, [94, 92, 21], ⟨359, true, (301251/1000000)⟩⟩, ⟨.polynomial 68, [92, 88, 23], ⟨456, true, (290773/1000000)⟩⟩, ⟨.polynomial 61, [90, 89, 20], ⟨146, true, (77727/250000)⟩⟩, ⟨.polynomial 62, [90, 89, 31], ⟨469, true, (319857/1000000)⟩⟩]
def state48 : List Endpoint := [⟨469, true, (319857/1000000)⟩, ⟨146, true, (77727/250000)⟩, ⟨456, true, (290773/1000000)⟩, ⟨359, true, (301251/1000000)⟩, ⟨129, true, (161947/500000)⟩, ⟨125, true, (194121/500000)⟩, ⟨249, true, (405147/1000000)⟩, ⟨123, true, (309407/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 1, [18, 109, 114, 58, 81], ⟨15, true, (931/8000)⟩⟩, ⟨.polynomial 2, [14, 108, 113, 18, 81], ⟨56, true, (15939/125000)⟩⟩, ⟨.polynomial 5, [18, 105, 8, 106, 74], ⟨246, true, (181599/1000000)⟩⟩, ⟨.polynomial 6, [120, 59, 21, 109, 80], ⟨38, true, (100233/1000000)⟩⟩, ⟨.polynomial 7, [11, 104, 110, 105, 82], ⟨138, true, (26733/250000)⟩⟩, ⟨.polynomial 10, [21, 96, 2, 97, 32], ⟨247, true, (36433/250000)⟩⟩, ⟨.polynomial 12, [24, 95, 5, 9, 76], ⟨59, true, (114853/1000000)⟩⟩, ⟨.polynomial 69, [25, 33, 5, 105, 44], ⟨57, true, (67963/500000)⟩⟩]
def state49 : List Endpoint := [⟨57, true, (67963/500000)⟩, ⟨59, true, (114853/1000000)⟩, ⟨247, true, (36433/250000)⟩, ⟨138, true, (26733/250000)⟩, ⟨38, true, (100233/1000000)⟩, ⟨246, true, (181599/1000000)⟩, ⟨56, true, (15939/125000)⟩, ⟨15, true, (931/8000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨57, true, (67963/500000)⟩, ⟨59, true, (114853/1000000)⟩, ⟨247, true, (36433/250000)⟩, ⟨138, true, (26733/250000)⟩, ⟨38, true, (100233/1000000)⟩, ⟨56, true, (15939/125000)⟩, ⟨15, true, (931/8000)⟩, ⟨469, true, (319857/1000000)⟩, ⟨146, true, (77727/250000)⟩, ⟨456, true, (290773/1000000)⟩, ⟨359, true, (301251/1000000)⟩, ⟨129, true, (161947/500000)⟩, ⟨125, true, (194121/500000)⟩, ⟨123, true, (309407/1000000)⟩, ⟨235, true, (95103/250000)⟩, ⟨78, true, (77547/250000)⟩, ⟨49, true, (8937/25000)⟩, ⟨48, true, (421563/1000000)⟩, ⟨14, true, (41337/125000)⟩, ⟨37, true, (169777/500000)⟩, ⟨27, true, (292693/1000000)⟩, ⟨124, true, (706543/1000000)⟩, ⟨58, true, (704623/1000000)⟩, ⟨35, true, (704623/1000000)⟩, ⟨378, true, (95757/1000000)⟩, ⟨267, true, (106693/1000000)⟩, ⟨127, true, (357043/1000000)⟩, ⟨579, true, (115251/1000000)⟩, ⟨146, false, (141693/250000)⟩, ⟨27, false, (567117/1000000)⟩, ⟨179, true, (136187/1000000)⟩, ⟨237, true, (48603/250000)⟩, ⟨236, true, (123407/1000000)⟩, ⟨478, true, (63761/500000)⟩, ⟨356, true, (384049/1000000)⟩, ⟨145, true, (32413/250000)⟩, ⟨39, true, (382069/1000000)⟩, ⟨347, true, (123269/1000000)⟩, ⟨149, true, (129459/1000000)⟩, ⟨37, false, (323/500)⟩, ⟨135, false, (54737/62500)⟩, ⟨349, false, (50509331583/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (23329/31250)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨58, false, (109437/125000)⟩, ⟨48, false, (374349/500000)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨13, false, (20490741213/31250000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨12, false, (39393119619/100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨345, true, (7763/62500)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 31, 32, 33, 35, 39, 42, 43, 44, 49, 52, 55, 58, 60, 65, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 70, [14, 59, 12, 10, 40], ⟨259, true, (173941/1000000)⟩⟩, ⟨.polynomial 75, [87, 63, 19, 27, 46], ⟨17, true, (72561/500000)⟩⟩, ⟨.polynomial 71, [15, 40, 13, 73, 47], ⟨139, true, (52281/250000)⟩⟩, ⟨.polynomial 14, [24, 62, 14, 38, 46], ⟨149, true, (129533/1000000)⟩⟩, ⟨.polynomial 15, [8, 68, 26, 74, 54], ⟨358, true, (3999/40000)⟩⟩, ⟨.polynomial 63, [87, 16, 12, 91, 21, 79, 50], ⟨69, true, (21327/200000)⟩⟩, ⟨.polynomial 23, [29, 79, 16, 91, 7, 38, 57], ⟨256, true, (803/6250)⟩⟩, ⟨.polynomial 24, [17, 27, 8, 38, 43, 82, 60], ⟨279, true, (83373/500000)⟩⟩]
def state50 : List Endpoint := [⟨279, true, (83373/500000)⟩, ⟨256, true, (803/6250)⟩, ⟨69, true, (21327/200000)⟩, ⟨358, true, (3999/40000)⟩, ⟨149, true, (129533/1000000)⟩, ⟨139, true, (52281/250000)⟩, ⟨17, true, (72561/500000)⟩, ⟨259, true, (173941/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 72, [67, 40, 19, 42, 7, 75, 51], ⟨369, true, (11429/62500)⟩⟩, ⟨.polynomial 29, [30, 75, 5, 40, 20, 46, 53], ⟨137, true, (151209/1000000)⟩⟩, ⟨.polynomial 65, [33, 43, 5, 91, 14, 75, 59], ⟨347, true, (1239/10000)⟩⟩, ⟨.polynomial 30, [32, 38, 7, 86, 22, 76, 55], ⟨157, true, (28573/200000)⟩⟩, ⟨.polynomial 66, [97, 6, 85], ⟨29, true, (58527/200000)⟩⟩, ⟨.polynomial 36, [96, 7, 4], ⟨39, true, (382499/1000000)⟩⟩, ⟨.polynomial 37, [95, 14, 79], ⟨45, true, (160963/500000)⟩⟩, ⟨.polynomial 38, [96, 13, 77], ⟨14, true, (165561/500000)⟩⟩]
def state51 : List Endpoint := [⟨14, true, (165561/500000)⟩, ⟨45, true, (160963/500000)⟩, ⟨39, true, (382499/1000000)⟩, ⟨29, true, (58527/200000)⟩, ⟨157, true, (28573/200000)⟩, ⟨347, true, (1239/10000)⟩, ⟨137, true, (151209/1000000)⟩, ⟨369, true, (11429/62500)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 42, [18, 8, 76], ⟨249, true, (202739/500000)⟩⟩, ⟨.polynomial 73, [26, 45], ⟨145, true, (32419/250000)⟩⟩, ⟨.polynomial 74, [0], ⟨134, false, (217581/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [48, 44, 97, 104, 98, 30, 49], ⟨169, true, (27589/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [74, 93, 14, 105, 43, 34, 30], ⟨356, true, (192143/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [75, 94, 15, 106, 40, 52, 87], ⟨367, true, (153971/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [75, 1, 27, 105, 39, 92, 86], ⟨468, true, (237169/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [76, 2, 28, 106, 45, 18], ⟨568, true, (64747/200000)⟩⟩]
def state52 : List Endpoint := [⟨568, true, (64747/200000)⟩, ⟨468, true, (237169/1000000)⟩, ⟨367, true, (153971/1000000)⟩, ⟨356, true, (192143/500000)⟩, ⟨169, true, (27589/200000)⟩, ⟨134, false, (217581/250000)⟩, ⟨145, true, (32419/250000)⟩, ⟨249, true, (202739/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [77, 92, 24, 43, 41, 94, 88], ⟨478, true, (127889/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [77, 92, 105, 108, 40, 49, 82], ⟨678, true, (24839/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [65, 4, 104, 109, 32, 95, 14], ⟨156, true, (166837/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [66, 5, 105, 110, 28, 37, 54], ⟨569, true, (8859/62500)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [78, 5, 105, 110, 13, 50], ⟨56, true, (127513/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [79, 6, 106, 111, 82, 101, 24], ⟨356, false, (630371/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [79, 6, 107, 1, 117, 44, 106], ⟨236, true, (12353/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [80, 89, 46, 31, 118, 45, 107], ⟨237, true, (194829/1000000)⟩⟩]
def state53 : List Endpoint := [⟨237, true, (194829/1000000)⟩, ⟨236, true, (12353/100000)⟩, ⟨356, false, (630371/1000000)⟩, ⟨56, true, (127513/1000000)⟩, ⟨569, true, (8859/62500)⟩, ⟨156, true, (166837/1000000)⟩, ⟨678, true, (24839/200000)⟩, ⟨478, true, (127889/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨237, true, (194829/1000000)⟩, ⟨236, true, (12353/100000)⟩, ⟨356, false, (630371/1000000)⟩, ⟨56, true, (127513/1000000)⟩, ⟨569, true, (8859/62500)⟩, ⟨156, true, (166837/1000000)⟩, ⟨678, true, (24839/200000)⟩, ⟨478, true, (127889/1000000)⟩, ⟨468, true, (237169/1000000)⟩, ⟨367, true, (153971/1000000)⟩, ⟨356, true, (192143/500000)⟩, ⟨169, true, (27589/200000)⟩, ⟨134, false, (217581/250000)⟩, ⟨145, true, (32419/250000)⟩, ⟨249, true, (202739/500000)⟩, ⟨14, true, (165561/500000)⟩, ⟨39, true, (382499/1000000)⟩, ⟨29, true, (58527/200000)⟩, ⟨157, true, (28573/200000)⟩, ⟨347, true, (1239/10000)⟩, ⟨137, true, (151209/1000000)⟩, ⟨279, true, (83373/500000)⟩, ⟨256, true, (803/6250)⟩, ⟨358, true, (3999/40000)⟩, ⟨149, true, (129533/1000000)⟩, ⟨139, true, (52281/250000)⟩, ⟨59, true, (114853/1000000)⟩, ⟨247, true, (36433/250000)⟩, ⟨138, true, (26733/250000)⟩, ⟨469, true, (319857/1000000)⟩, ⟨146, true, (77727/250000)⟩, ⟨359, true, (301251/1000000)⟩, ⟨129, true, (161947/500000)⟩, ⟨123, true, (309407/1000000)⟩, ⟨49, true, (8937/25000)⟩, ⟨124, true, (706543/1000000)⟩, ⟨35, true, (704623/1000000)⟩, ⟨127, true, (357043/1000000)⟩, ⟨579, true, (115251/1000000)⟩, ⟨37, false, (323/500)⟩, ⟨135, false, (54737/62500)⟩, ⟨349, false, (50509331583/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (23329/31250)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨58, false, (109437/125000)⟩, ⟨48, false, (374349/500000)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨13, false, (20490741213/31250000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨12, false, (39393119619/100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 27, 28, 29, 33, 34, 35, 39, 40, 42, 43, 45, 48, 53, 55, 58, 59, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [47, 68, 74, 0, 32, 25, 59], ⟨179, true, (13623/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [47, 66, 75, 28, 18, 35, 27], ⟨79, true, (42879/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [48, 67, 76, 29, 74, 31, 6], ⟨679, true, (133871/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, true⟩, [48, 65, 40, 30, 59, 58], ⟨27, false, (5671/10000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,1, true⟩, [49, 66, 41, 31, 89, 19], ⟨17, true, (145297/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [48, 10, 78, 27, 80, 28, 33], ⟨368, true, (23983/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [48, 17, 78, 79, 41, 20], ⟨246, true, (181653/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [49, 18, 79, 80, 52, 31], ⟨146, false, (14169/25000)⟩⟩]
def state54 : List Endpoint := [⟨146, false, (14169/25000)⟩, ⟨246, true, (181653/1000000)⟩, ⟨368, true, (23983/250000)⟩, ⟨17, true, (145297/1000000)⟩, ⟨27, false, (5671/10000)⟩, ⟨679, true, (133871/1000000)⟩, ⟨79, true, (42879/250000)⟩, ⟨179, true, (13623/100000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [50, 19, 80, 81, 82, 26, 46], ⟨567, true, (5239/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [21, 71, 29, 28, 40, 72, 68], ⟨579, true, (115253/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [51, 70, 76, 29, 43, 45, 42], ⟨127, true, (357329/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [52, 71, 77, 30, 12, 4, 83], ⟨267, true, (21343/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [53, 72, 78, 31, 79, 42, 23], ⟨167, true, (124967/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [15, 4, 22, 81, 49, 16], ⟨57, true, (67967/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 1, 75, 76, 49, 7], ⟨247, true, (9109/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [7, 2, 76, 77, 85, 43, 9], ⟨378, true, (95767/1000000)⟩⟩]
def state55 : List Endpoint := [⟨378, true, (95767/1000000)⟩, ⟨247, true, (9109/62500)⟩, ⟨57, true, (67967/500000)⟩, ⟨167, true, (124967/1000000)⟩, ⟨267, true, (21343/200000)⟩, ⟨127, true, (357329/1000000)⟩, ⟨579, true, (115253/1000000)⟩, ⟨567, true, (5239/50000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 45, [93, 7], ⟨35, true, (70463/100000)⟩⟩, ⟨.polynomial 46, [94, 8], ⟨58, true, (70463/100000)⟩⟩, ⟨.polynomial 47, [6, 79], ⟨124, true, (141313/200000)⟩⟩, ⟨.polynomial 49, [103, 96, 7], ⟨27, true, (58543/200000)⟩⟩, ⟨.polynomial 50, [102, 97, 29], ⟨37, true, (339971/1000000)⟩⟩, ⟨.polynomial 51, [101, 7, 86], ⟨45, true, (160967/500000)⟩⟩, ⟨.polynomial 52, [102, 17, 84], ⟨14, true, (331297/1000000)⟩⟩, ⟨.polynomial 53, [104, 99, 31], ⟨48, true, (423169/1000000)⟩⟩]
def state56 : List Endpoint := [⟨48, true, (423169/1000000)⟩, ⟨14, true, (331297/1000000)⟩, ⟨45, true, (160967/500000)⟩, ⟨37, true, (339971/1000000)⟩, ⟨27, true, (58543/200000)⟩, ⟨124, true, (141313/200000)⟩, ⟨58, true, (70463/100000)⟩, ⟨35, true, (70463/100000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 54, [104, 22, 84], ⟨49, true, (89379/250000)⟩⟩, ⟨.polynomial 55, [102, 101, 31], ⟨78, true, (62039/200000)⟩⟩, ⟨.polynomial 56, [26, 100, 94], ⟨235, true, (380829/1000000)⟩⟩, ⟨.polynomial 57, [28, 100, 94], ⟨123, true, (30953/100000)⟩⟩, ⟨.polynomial 67, [13, 49, 88], ⟨249, true, (40549/100000)⟩⟩, ⟨.polynomial 58, [51, 102, 34], ⟨125, true, (388317/1000000)⟩⟩, ⟨.polynomial 59, [103, 102, 41], ⟨129, true, (64789/200000)⟩⟩, ⟨.polynomial 60, [99, 97, 21], ⟨359, true, (301253/1000000)⟩⟩]
def state57 : List Endpoint := [⟨359, true, (301253/1000000)⟩, ⟨129, true, (64789/200000)⟩, ⟨125, true, (388317/1000000)⟩, ⟨249, true, (40549/100000)⟩, ⟨123, true, (30953/100000)⟩, ⟨235, true, (380829/1000000)⟩, ⟨78, true, (62039/200000)⟩, ⟨49, true, (89379/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨359, true, (301253/1000000)⟩, ⟨129, true, (64789/200000)⟩, ⟨125, true, (388317/1000000)⟩, ⟨249, true, (40549/100000)⟩, ⟨123, true, (30953/100000)⟩, ⟨235, true, (380829/1000000)⟩, ⟨78, true, (62039/200000)⟩, ⟨49, true, (89379/250000)⟩, ⟨48, true, (423169/1000000)⟩, ⟨14, true, (331297/1000000)⟩, ⟨45, true, (160967/500000)⟩, ⟨37, true, (339971/1000000)⟩, ⟨27, true, (58543/200000)⟩, ⟨124, true, (141313/200000)⟩, ⟨58, true, (70463/100000)⟩, ⟨35, true, (70463/100000)⟩, ⟨378, true, (95767/1000000)⟩, ⟨167, true, (124967/1000000)⟩, ⟨267, true, (21343/200000)⟩, ⟨127, true, (357329/1000000)⟩, ⟨579, true, (115253/1000000)⟩, ⟨567, true, (5239/50000)⟩, ⟨146, false, (14169/25000)⟩, ⟨27, false, (5671/10000)⟩, ⟨679, true, (133871/1000000)⟩, ⟨179, true, (13623/100000)⟩, ⟨237, true, (194829/1000000)⟩, ⟨236, true, (12353/100000)⟩, ⟨356, false, (630371/1000000)⟩, ⟨478, true, (127889/1000000)⟩, ⟨356, true, (192143/500000)⟩, ⟨145, true, (32419/250000)⟩, ⟨39, true, (382499/1000000)⟩, ⟨358, true, (3999/40000)⟩, ⟨149, true, (129533/1000000)⟩, ⟨59, true, (114853/1000000)⟩, ⟨37, false, (323/500)⟩, ⟨135, false, (54737/62500)⟩, ⟨349, false, (50509331583/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (23329/31250)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨58, false, (109437/125000)⟩, ⟨48, false, (374349/500000)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨13, false, (20490741213/31250000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨12, false, (39393119619/100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 28, 29, 31, 32, 33, 34, 39, 42, 45, 48, 55, 56, 58, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 68, [61, 58, 21], ⟨456, true, (14539/50000)⟩⟩, ⟨.polynomial 61, [60, 59, 18], ⟨146, true, (310967/1000000)⟩⟩, ⟨.polynomial 62, [60, 59, 26], ⟨469, true, (319871/1000000)⟩⟩, ⟨.polynomial 1, [18, 77, 82, 38, 51], ⟨15, true, (116379/1000000)⟩⟩, ⟨.polynomial 2, [14, 76, 81, 18, 51], ⟨56, true, (25503/200000)⟩⟩, ⟨.polynomial 5, [18, 73, 8, 74, 44], ⟨246, true, (90829/500000)⟩⟩, ⟨.polynomial 6, [88, 39, 21, 77, 50], ⟨38, true, (20047/200000)⟩⟩, ⟨.polynomial 7, [11, 73, 78, 74, 52], ⟨138, true, (2139/20000)⟩⟩]
def state58 : List Endpoint := [⟨138, true, (2139/20000)⟩, ⟨38, true, (20047/200000)⟩, ⟨246, true, (90829/500000)⟩, ⟨56, true, (25503/200000)⟩, ⟨15, true, (116379/1000000)⟩, ⟨469, true, (319871/1000000)⟩, ⟨146, true, (310967/1000000)⟩, ⟨456, true, (14539/50000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 10, [21, 66, 2, 67, 30], ⟨247, true, (145749/1000000)⟩⟩, ⟨.polynomial 12, [24, 65, 5, 9, 46], ⟨59, true, (14357/125000)⟩⟩, ⟨.polynomial 69, [25, 31, 5, 74, 38], ⟨57, true, (27187/200000)⟩⟩, ⟨.polynomial 70, [16, 67, 13, 11, 48], ⟨259, true, (43503/250000)⟩⟩, ⟨.polynomial 75, [93, 71, 21, 31, 54], ⟨17, true, (145477/1000000)⟩⟩, ⟨.polynomial 71, [17, 47, 14, 80, 55], ⟨139, true, (104597/500000)⟩⟩, ⟨.polynomial 14, [27, 70, 15, 45, 54], ⟨149, true, (129553/1000000)⟩⟩, ⟨.polynomial 15, [8, 75, 29, 81, 62], ⟨358, true, (12497/125000)⟩⟩]
def state59 : List Endpoint := [⟨358, true, (12497/125000)⟩, ⟨149, true, (129553/1000000)⟩, ⟨139, true, (104597/500000)⟩, ⟨17, true, (145477/1000000)⟩, ⟨259, true, (43503/250000)⟩, ⟨57, true, (27187/200000)⟩, ⟨59, true, (14357/125000)⟩, ⟨247, true, (145749/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 63, [93, 17, 13, 97, 23, 85, 58], ⟨69, true, (53323/500000)⟩⟩, ⟨.polynomial 23, [32, 85, 17, 97, 7, 44, 65], ⟨256, true, (64249/500000)⟩⟩, ⟨.polynomial 24, [18, 30, 8, 44, 50, 88, 68], ⟨279, true, (33371/200000)⟩⟩, ⟨.polynomial 72, [75, 46, 20, 49, 7, 82, 59], ⟨369, true, (91501/500000)⟩⟩, ⟨.polynomial 65, [35, 49, 4, 96, 13, 81, 66], ⟨347, true, (124197/1000000)⟩⟩, ⟨.polynomial 30, [34, 41, 6, 91, 22, 82, 62], ⟨157, true, (142877/1000000)⟩⟩, ⟨.polynomial 66, [102, 5, 90], ⟨29, true, (146323/500000)⟩⟩, ⟨.polynomial 36, [101, 6, 3], ⟨39, true, (47831/125000)⟩⟩]
def state60 : List Endpoint := [⟨39, true, (47831/125000)⟩, ⟨29, true, (146323/500000)⟩, ⟨157, true, (142877/1000000)⟩, ⟨347, true, (124197/1000000)⟩, ⟨369, true, (91501/500000)⟩, ⟨279, true, (33371/200000)⟩, ⟨256, true, (64249/500000)⟩, ⟨69, true, (53323/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 38, [100, 11, 83], ⟨14, true, (331477/1000000)⟩⟩, ⟨.polynomial 42, [16, 6, 82], ⟨249, true, (101401/250000)⟩⟩, ⟨.polynomial 73, [25, 48], ⟨145, true, (64841/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [50, 45, 100, 107, 101, 28, 52], ⟨169, true, (68981/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [79, 96, 11, 108, 43, 33, 28], ⟨356, true, (384371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [80, 97, 12, 109, 40, 55, 91], ⟨367, true, (154123/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [80, 1, 25, 108, 38, 96, 90], ⟨468, true, (47581/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [81, 2, 26, 109, 45, 15], ⟨568, true, (323807/1000000)⟩⟩]
def state61 : List Endpoint := [⟨568, true, (323807/1000000)⟩, ⟨468, true, (47581/200000)⟩, ⟨367, true, (154123/1000000)⟩, ⟨356, true, (384371/1000000)⟩, ⟨169, true, (68981/500000)⟩, ⟨145, true, (64841/500000)⟩, ⟨249, true, (101401/250000)⟩, ⟨14, true, (331477/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [82, 96, 21, 43, 40, 98, 92], ⟨478, true, (6403/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [82, 96, 108, 111, 39, 49, 87], ⟨678, true, (124197/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [70, 4, 107, 112, 30, 99, 12], ⟨156, true, (83421/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [71, 5, 108, 113, 25, 35, 55], ⟨569, true, (141747/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [82, 4, 108, 31, 118, 41, 107], ⟨236, true, (61787/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [83, 92, 43, 26, 119, 42, 108], ⟨237, true, (9749/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [82, 102, 108, 0, 39, 24, 94], ⟨179, true, (27249/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [82, 100, 109, 30, 16, 46, 29], ⟨79, true, (6861/40000)⟩⟩]
def state62 : List Endpoint := [⟨79, true, (6861/40000)⟩, ⟨179, true, (27249/200000)⟩, ⟨237, true, (9749/50000)⟩, ⟨236, true, (61787/500000)⟩, ⟨569, true, (141747/1000000)⟩, ⟨156, true, (83421/500000)⟩, ⟨678, true, (124197/1000000)⟩, ⟨478, true, (6403/50000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨79, true, (6861/40000)⟩, ⟨179, true, (27249/200000)⟩, ⟨237, true, (9749/50000)⟩, ⟨236, true, (61787/500000)⟩, ⟨569, true, (141747/1000000)⟩, ⟨156, true, (83421/500000)⟩, ⟨678, true, (124197/1000000)⟩, ⟨478, true, (6403/50000)⟩, ⟨468, true, (47581/200000)⟩, ⟨367, true, (154123/1000000)⟩, ⟨356, true, (384371/1000000)⟩, ⟨169, true, (68981/500000)⟩, ⟨145, true, (64841/500000)⟩, ⟨249, true, (101401/250000)⟩, ⟨14, true, (331477/1000000)⟩, ⟨39, true, (47831/125000)⟩, ⟨157, true, (142877/1000000)⟩, ⟨347, true, (124197/1000000)⟩, ⟨279, true, (33371/200000)⟩, ⟨256, true, (64249/500000)⟩, ⟨358, true, (12497/125000)⟩, ⟨149, true, (129553/1000000)⟩, ⟨59, true, (14357/125000)⟩, ⟨247, true, (145749/1000000)⟩, ⟨138, true, (2139/20000)⟩, ⟨38, true, (20047/200000)⟩, ⟨56, true, (25503/200000)⟩, ⟨469, true, (319871/1000000)⟩, ⟨146, true, (310967/1000000)⟩, ⟨359, true, (301253/1000000)⟩, ⟨129, true, (64789/200000)⟩, ⟨123, true, (30953/100000)⟩, ⟨124, true, (141313/200000)⟩, ⟨35, true, (70463/100000)⟩, ⟨127, true, (357329/1000000)⟩, ⟨579, true, (115253/1000000)⟩, ⟨356, false, (630371/1000000)⟩, ⟨37, false, (323/500)⟩, ⟨135, false, (54737/62500)⟩, ⟨349, false, (50509331583/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (23329/31250)⟩, ⟨58, false, (109437/125000)⟩, ⟨48, false, (374349/500000)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨13, false, (20490741213/31250000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨12, false, (39393119619/100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 24, 25, 30, 31, 32, 33, 35, 37, 38, 40, 41, 44, 53, 55, 59, 60, 68, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [44, 61, 69, 23, 67, 27, 4], ⟨679, true, (1071/8000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, true⟩, [44, 60, 35, 24, 54, 53], ⟨27, false, (113419/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,1, true⟩, [45, 61, 36, 25, 82, 16], ⟨17, true, (2911/20000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [44, 8, 71, 22, 73, 23, 27], ⟨368, true, (1499/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [44, 15, 71, 72, 36, 17], ⟨246, true, (181677/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [45, 16, 72, 73, 48, 26], ⟨146, false, (566757/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [46, 17, 73, 74, 75, 22, 41], ⟨567, true, (52391/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [46, 64, 69, 24, 38, 39, 37], ⟨127, true, (71487/200000)⟩⟩]
def state63 : List Endpoint := [⟨127, true, (71487/200000)⟩, ⟨567, true, (52391/500000)⟩, ⟨146, false, (566757/1000000)⟩, ⟨246, true, (181677/1000000)⟩, ⟨368, true, (1499/15625)⟩, ⟨17, true, (2911/20000)⟩, ⟨27, false, (113419/200000)⟩, ⟨679, true, (1071/8000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [47, 65, 70, 25, 11, 3, 75], ⟨267, true, (106723/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [48, 66, 71, 26, 72, 37, 20], ⟨167, true, (1953/15625)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [46, 3, 19, 74, 43, 36], ⟨57, true, (67969/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [5, 1, 69, 70, 43, 6], ⟨247, true, (18219/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [6, 2, 70, 71, 77, 36, 8], ⟨378, true, (9577/100000)⟩⟩, ⟨.polynomial 45, [85, 6], ⟨35, true, (88079/125000)⟩⟩, ⟨.polynomial 46, [86, 7], ⟨58, true, (88079/125000)⟩⟩, ⟨.polynomial 47, [6, 73], ⟨124, true, (706573/1000000)⟩⟩]
def state64 : List Endpoint := [⟨124, true, (706573/1000000)⟩, ⟨58, true, (88079/125000)⟩, ⟨35, true, (88079/125000)⟩, ⟨378, true, (9577/100000)⟩, ⟨247, true, (18219/125000)⟩, ⟨57, true, (67969/500000)⟩, ⟨167, true, (1953/15625)⟩, ⟨267, true, (106723/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 49, [95, 88, 7], ⟨27, true, (292723/1000000)⟩⟩, ⟨.polynomial 50, [94, 89, 26], ⟨37, true, (340123/1000000)⟩⟩, ⟨.polynomial 51, [93, 7, 79], ⟨45, true, (160969/500000)⟩⟩, ⟨.polynomial 52, [94, 16, 78], ⟨14, true, (6631/20000)⟩⟩, ⟨.polynomial 53, [96, 91, 28], ⟨48, true, (84781/200000)⟩⟩, ⟨.polynomial 54, [96, 21, 78], ⟨49, true, (14301/40000)⟩⟩, ⟨.polynomial 55, [94, 93, 28], ⟨78, true, (310197/1000000)⟩⟩, ⟨.polynomial 56, [25, 92, 87], ⟨235, true, (19049/50000)⟩⟩]
def state65 : List Endpoint := [⟨235, true, (19049/50000)⟩, ⟨78, true, (310197/1000000)⟩, ⟨49, true, (14301/40000)⟩, ⟨48, true, (84781/200000)⟩, ⟨14, true, (6631/20000)⟩, ⟨45, true, (160969/500000)⟩, ⟨37, true, (340123/1000000)⟩, ⟨27, true, (292723/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 57, [27, 92, 87], ⟨123, true, (154787/500000)⟩⟩, ⟨.polynomial 67, [13, 43, 82], ⟨249, true, (405607/1000000)⟩⟩, ⟨.polynomial 58, [45, 94, 31], ⟨125, true, (19417/50000)⟩⟩, ⟨.polynomial 59, [95, 94, 38], ⟨129, true, (161981/500000)⟩⟩, ⟨.polynomial 61, [87, 86, 18], ⟨146, true, (19437/62500)⟩⟩, ⟨.polynomial 62, [87, 86, 28], ⟨469, true, (2559/8000)⟩⟩, ⟨.polynomial 1, [16, 103, 108, 52, 78], ⟨15, true, (116381/1000000)⟩⟩, ⟨.polynomial 2, [12, 102, 107, 16, 78], ⟨56, true, (31879/250000)⟩⟩]
def state66 : List Endpoint := [⟨56, true, (31879/250000)⟩, ⟨15, true, (116381/1000000)⟩, ⟨469, true, (2559/8000)⟩, ⟨146, true, (19437/62500)⟩, ⟨129, true, (161981/500000)⟩, ⟨125, true, (19417/50000)⟩, ⟨249, true, (405607/1000000)⟩, ⟨123, true, (154787/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨56, true, (31879/250000)⟩, ⟨15, true, (116381/1000000)⟩, ⟨469, true, (2559/8000)⟩, ⟨146, true, (19437/62500)⟩, ⟨129, true, (161981/500000)⟩, ⟨125, true, (19417/50000)⟩, ⟨249, true, (405607/1000000)⟩, ⟨123, true, (154787/500000)⟩, ⟨235, true, (19049/50000)⟩, ⟨78, true, (310197/1000000)⟩, ⟨49, true, (14301/40000)⟩, ⟨48, true, (84781/200000)⟩, ⟨14, true, (6631/20000)⟩, ⟨37, true, (340123/1000000)⟩, ⟨27, true, (292723/1000000)⟩, ⟨124, true, (706573/1000000)⟩, ⟨58, true, (88079/125000)⟩, ⟨35, true, (88079/125000)⟩, ⟨378, true, (9577/100000)⟩, ⟨57, true, (67969/500000)⟩, ⟨267, true, (106723/1000000)⟩, ⟨127, true, (71487/200000)⟩, ⟨146, false, (566757/1000000)⟩, ⟨27, false, (113419/200000)⟩, ⟨179, true, (27249/200000)⟩, ⟨237, true, (9749/50000)⟩, ⟨236, true, (61787/500000)⟩, ⟨478, true, (6403/50000)⟩, ⟨356, true, (384371/1000000)⟩, ⟨145, true, (64841/500000)⟩, ⟨39, true, (47831/125000)⟩, ⟨149, true, (129553/1000000)⟩, ⟨38, true, (20047/200000)⟩, ⟨359, true, (301253/1000000)⟩, ⟨579, true, (115253/1000000)⟩, ⟨356, false, (630371/1000000)⟩, ⟨37, false, (323/500)⟩, ⟨135, false, (54737/62500)⟩, ⟨349, false, (50509331583/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (23329/31250)⟩, ⟨58, false, (109437/125000)⟩, ⟨48, false, (374349/500000)⟩, ⟨13, false, (20490741213/31250000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨12, false, (39393119619/100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 23, 24, 26, 30, 33, 34, 35, 39, 42, 44, 47, 53, 57, 61, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 5, [15, 65, 6, 66, 39], ⟨246, true, (181679/1000000)⟩⟩, ⟨.polynomial 10, [16, 57, 0, 58, 23], ⟨247, true, (72877/500000)⟩⟩, ⟨.polynomial 12, [19, 56, 3, 35, 39], ⟨59, true, (114857/1000000)⟩⟩, ⟨.polynomial 70, [11, 57, 8, 36, 40], ⟨259, true, (43509/250000)⟩⟩, ⟨.polynomial 75, [81, 61, 16, 25, 46], ⟨17, true, (145621/1000000)⟩⟩, ⟨.polynomial 71, [12, 36, 9, 69, 47], ⟨139, true, (3269/15625)⟩⟩, ⟨.polynomial 14, [21, 60, 10, 35, 46], ⟨149, true, (129559/1000000)⟩⟩, ⟨.polynomial 15, [39, 65, 23, 70, 53], ⟨358, true, (99977/1000000)⟩⟩]
def state67 : List Endpoint := [⟨358, true, (99977/1000000)⟩, ⟨149, true, (129559/1000000)⟩, ⟨139, true, (3269/15625)⟩, ⟨17, true, (145621/1000000)⟩, ⟨259, true, (43509/250000)⟩, ⟨59, true, (114857/1000000)⟩, ⟨247, true, (72877/500000)⟩, ⟨246, true, (181679/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 63, [82, 12, 10, 85, 18, 74, 50], ⟨69, true, (106649/1000000)⟩⟩, ⟨.polynomial 24, [42, 23, 6, 34, 39, 76, 57], ⟨279, true, (83447/500000)⟩⟩, ⟨.polynomial 72, [64, 36, 14, 38, 6, 71, 50], ⟨369, true, (3661/20000)⟩⟩, ⟨.polynomial 65, [28, 38, 3, 84, 43, 70, 56], ⟨347, true, (24867/200000)⟩⟩, ⟨.polynomial 30, [27, 46, 5, 79, 16, 71, 53], ⟨157, true, (142881/1000000)⟩⟩, ⟨.polynomial 66, [89, 4, 78], ⟨29, true, (292649/1000000)⟩⟩, ⟨.polynomial 36, [89, 5, 3], ⟨39, true, (382699/1000000)⟩⟩, ⟨.polynomial 38, [88, 10, 72], ⟨14, true, (331621/1000000)⟩⟩]
def state68 : List Endpoint := [⟨14, true, (331621/1000000)⟩, ⟨39, true, (382699/1000000)⟩, ⟨29, true, (292649/1000000)⟩, ⟨157, true, (142881/1000000)⟩, ⟨347, true, (24867/200000)⟩, ⟨369, true, (3661/20000)⟩, ⟨279, true, (83447/500000)⟩, ⟨69, true, (106649/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 42, [14, 6, 71], ⟨249, true, (25353/62500)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [40, 37, 87, 93, 88, 21, 41], ⟨169, true, (8623/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [67, 83, 9, 94, 35, 26, 51], ⟨356, true, (384401/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [68, 84, 10, 95, 32, 44, 79], ⟨367, true, (77089/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [68, 1, 20, 95, 31, 83, 78], ⟨468, true, (1489/6250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [69, 2, 21, 96, 37, 13], ⟨568, true, (40479/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [70, 84, 41, 35, 33, 85, 80], ⟨478, true, (64069/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [70, 84, 95, 98, 32, 41, 75], ⟨678, true, (62099/500000)⟩⟩]
def state69 : List Endpoint := [⟨678, true, (62099/500000)⟩, ⟨478, true, (64069/500000)⟩, ⟨568, true, (40479/125000)⟩, ⟨468, true, (1489/6250)⟩, ⟨367, true, (77089/500000)⟩, ⟨356, true, (384401/1000000)⟩, ⟨169, true, (8623/62500)⟩, ⟨249, true, (25353/62500)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨678, true, (62099/500000)⟩, ⟨478, true, (64069/500000)⟩, ⟨568, true, (40479/125000)⟩, ⟨468, true, (1489/6250)⟩, ⟨367, true, (77089/500000)⟩, ⟨169, true, (8623/62500)⟩, ⟨249, true, (25353/62500)⟩, ⟨14, true, (331621/1000000)⟩, ⟨39, true, (382699/1000000)⟩, ⟨29, true, (292649/1000000)⟩, ⟨157, true, (142881/1000000)⟩, ⟨347, true, (24867/200000)⟩, ⟨358, true, (99977/1000000)⟩, ⟨149, true, (129559/1000000)⟩, ⟨139, true, (3269/15625)⟩, ⟨59, true, (114857/1000000)⟩, ⟨247, true, (72877/500000)⟩, ⟨56, true, (31879/250000)⟩, ⟨469, true, (2559/8000)⟩, ⟨146, true, (19437/62500)⟩, ⟨129, true, (161981/500000)⟩, ⟨123, true, (154787/500000)⟩, ⟨235, true, (19049/50000)⟩, ⟨78, true, (310197/1000000)⟩, ⟨49, true, (14301/40000)⟩, ⟨124, true, (706573/1000000)⟩, ⟨35, true, (88079/125000)⟩, ⟨57, true, (67969/500000)⟩, ⟨127, true, (71487/200000)⟩, ⟨38, true, (20047/200000)⟩, ⟨359, true, (301253/1000000)⟩, ⟨579, true, (115253/1000000)⟩, ⟨356, false, (630371/1000000)⟩, ⟨37, false, (323/500)⟩, ⟨349, false, (50509331583/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (23329/31250)⟩, ⟨58, false, (109437/125000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨12, false, (39393119619/100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 21, 22, 24, 26, 27, 28, 31, 32, 33, 34, 39, 41, 43, 45, 56, 57, 58, 59, 60, 62, 63, 66, 67, 68, 69, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [33, 4, 60, 64, 15, 30, 31], ⟨569, true, (35437/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [40, 3, 60, 18, 68, 23, 59], ⟨236, true, (12359/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [41, 46, 25, 29, 69, 24, 60], ⟨237, true, (97517/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [41, 56, 60, 0, 23, 17, 48], ⟨179, true, (109/800)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [41, 54, 61, 20, 13, 28, 19], ⟨79, true, (171527/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [42, 55, 62, 21, 60, 23, 4], ⟨679, true, (33469/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, true⟩, [42, 54, 34, 22, 49, 48], ⟨27, false, (567093/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,1, true⟩, [43, 55, 35, 23, 73, 14], ⟨17, true, (2913/20000)⟩⟩]
def state70 : List Endpoint := [⟨17, true, (2913/20000)⟩, ⟨27, false, (567093/1000000)⟩, ⟨679, true, (33469/250000)⟩, ⟨79, true, (171527/1000000)⟩, ⟨179, true, (109/800)⟩, ⟨237, true, (97517/500000)⟩, ⟨236, true, (12359/100000)⟩, ⟨569, true, (35437/250000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [43, 13, 63, 64, 33, 14], ⟨246, true, (90843/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [44, 14, 64, 65, 45, 22], ⟨146, false, (141689/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [45, 15, 65, 66, 67, 20, 41], ⟨567, true, (104783/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [45, 57, 62, 22, 32, 36, 31], ⟨127, true, (357473/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [46, 58, 63, 23, 10, 3, 67], ⟨267, true, (53363/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [47, 59, 64, 24, 65, 32, 18], ⟨167, true, (31251/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [46, 3, 18, 67, 40, 31], ⟨57, true, (135939/1000000)⟩⟩, ⟨.polynomial 45, [75, 4], ⟨35, true, (704633/1000000)⟩⟩]
def state71 : List Endpoint := [⟨35, true, (704633/1000000)⟩, ⟨57, true, (135939/1000000)⟩, ⟨167, true, (31251/250000)⟩, ⟨267, true, (53363/500000)⟩, ⟨127, true, (357473/1000000)⟩, ⟨567, true, (104783/1000000)⟩, ⟨146, false, (141689/250000)⟩, ⟨246, true, (90843/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 46, [76, 5], ⟨58, true, (704633/1000000)⟩⟩, ⟨.polynomial 47, [4, 64], ⟨124, true, (44161/62500)⟩⟩, ⟨.polynomial 49, [83, 78, 5], ⟨27, true, (146363/500000)⟩⟩, ⟨.polynomial 50, [83, 79, 23], ⟨37, true, (170089/500000)⟩⟩, ⟨.polynomial 52, [82, 12, 68], ⟨14, true, (6633/20000)⟩⟩, ⟨.polynomial 53, [84, 80, 24], ⟨48, true, (5303/12500)⟩⟩, ⟨.polynomial 54, [84, 17, 68], ⟨49, true, (357527/1000000)⟩⟩, ⟨.polynomial 55, [83, 82, 23], ⟨78, true, (155099/500000)⟩⟩]
def state72 : List Endpoint := [⟨78, true, (155099/500000)⟩, ⟨49, true, (357527/1000000)⟩, ⟨48, true, (5303/12500)⟩, ⟨14, true, (6633/20000)⟩, ⟨37, true, (170089/500000)⟩, ⟨27, true, (146363/500000)⟩, ⟨124, true, (44161/62500)⟩, ⟨58, true, (704633/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨78, true, (155099/500000)⟩, ⟨49, true, (357527/1000000)⟩, ⟨48, true, (5303/12500)⟩, ⟨14, true, (6633/20000)⟩, ⟨37, true, (170089/500000)⟩, ⟨27, true, (146363/500000)⟩, ⟨124, true, (44161/62500)⟩, ⟨58, true, (704633/1000000)⟩, ⟨35, true, (704633/1000000)⟩, ⟨57, true, (135939/1000000)⟩, ⟨167, true, (31251/250000)⟩, ⟨267, true, (53363/500000)⟩, ⟨127, true, (357473/1000000)⟩, ⟨146, false, (141689/250000)⟩, ⟨246, true, (90843/500000)⟩, ⟨27, false, (567093/1000000)⟩, ⟨679, true, (33469/250000)⟩, ⟨179, true, (109/800)⟩, ⟨237, true, (97517/500000)⟩, ⟨236, true, (12359/100000)⟩, ⟨478, true, (64069/500000)⟩, ⟨169, true, (8623/62500)⟩, ⟨39, true, (382699/1000000)⟩, ⟨358, true, (99977/1000000)⟩, ⟨59, true, (114857/1000000)⟩, ⟨56, true, (31879/250000)⟩, ⟨38, true, (20047/200000)⟩, ⟨359, true, (301253/1000000)⟩, ⟨349, false, (50509331583/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨58, false, (109437/125000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 20, 21, 22, 25, 29, 32, 36, 39, 41, 53, 54, 58, 59, 60, 63, 64, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 56, [18, 47, 43], ⟨235, true, (190517/500000)⟩⟩, ⟨.polynomial 57, [20, 47, 43], ⟨123, true, (30959/100000)⟩⟩, ⟨.polynomial 59, [48, 47, 23], ⟨129, true, (5062/15625)⟩⟩, ⟨.polynomial 61, [41, 40, 13], ⟨146, true, (77751/250000)⟩⟩, ⟨.polynomial 62, [41, 40, 20], ⟨469, true, (79969/250000)⟩⟩, ⟨.polynomial 10, [11, 42, 19, 43, 18], ⟨247, true, (36439/250000)⟩⟩, ⟨.polynomial 75, [62, 44, 9, 18, 36], ⟨17, true, (36419/250000)⟩⟩, ⟨.polynomial 63, [60, 4, 2, 63, 8, 53, 37], ⟨69, true, (2133/20000)⟩⟩]
def state73 : List Endpoint := [⟨69, true, (2133/20000)⟩, ⟨17, true, (36419/250000)⟩, ⟨247, true, (36439/250000)⟩, ⟨469, true, (79969/250000)⟩, ⟨146, true, (77751/250000)⟩, ⟨129, true, (5062/15625)⟩, ⟨123, true, (30959/100000)⟩, ⟨235, true, (190517/500000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 24, [35, 13, 32, 26, 30, 55, 40], ⟨279, true, (166907/1000000)⟩⟩, ⟨.polynomial 65, [17, 29, 32, 61, 35, 49, 40], ⟨347, true, (62199/500000)⟩⟩, ⟨.polynomial 38, [62, 3, 48], ⟨14, true, (82919/250000)⟩⟩, ⟨.polynomial 42, [5, 2, 47], ⟨249, true, (405663/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [27, 23, 62, 67, 63, 9, 29], ⟨169, true, (13797/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [46, 58, 5, 68, 21, 12, 40], ⟨356, true, (384411/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [47, 59, 6, 69, 18, 32, 55], ⟨367, true, (77099/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [47, 1, 40, 69, 17, 59, 54], ⟨468, true, (238391/1000000)⟩⟩]
def state74 : List Endpoint := [⟨468, true, (238391/1000000)⟩, ⟨367, true, (77099/500000)⟩, ⟨356, true, (384411/1000000)⟩, ⟨169, true, (13797/100000)⟩, ⟨249, true, (405663/1000000)⟩, ⟨14, true, (82919/250000)⟩, ⟨347, true, (62199/500000)⟩, ⟨279, true, (166907/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [48, 2, 41, 70, 23, 39], ⟨568, true, (1012/3125)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [49, 60, 26, 21, 19, 61, 56], ⟨478, true, (64087/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [49, 1, 67, 43, 75, 17, 66], ⟨236, true, (30899/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [50, 53, 19, 28, 76, 18, 67], ⟨237, true, (195053/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,1, true⟩, [50, 58, 32, 14, 76, 9], ⟨17, true, (145687/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [50, 8, 66, 67, 27, 9], ⟨246, true, (181689/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [50, 58, 63, 12, 20, 28, 19], ⟨127, true, (357487/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [51, 59, 64, 13, 4, 1, 68], ⟨267, true, (106727/1000000)⟩⟩]
def state75 : List Endpoint := [⟨267, true, (106727/1000000)⟩, ⟨127, true, (357487/1000000)⟩, ⟨246, true, (181689/1000000)⟩, ⟨17, true, (145687/1000000)⟩, ⟨237, true, (195053/1000000)⟩, ⟨236, true, (30899/250000)⟩, ⟨478, true, (64087/500000)⟩, ⟨568, true, (1012/3125)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨267, true, (106727/1000000)⟩, ⟨127, true, (357487/1000000)⟩, ⟨17, true, (145687/1000000)⟩, ⟨237, true, (195053/1000000)⟩, ⟨236, true, (30899/250000)⟩, ⟨478, true, (64087/500000)⟩, ⟨468, true, (238391/1000000)⟩, ⟨367, true, (77099/500000)⟩, ⟨169, true, (13797/100000)⟩, ⟨347, true, (62199/500000)⟩, ⟨146, true, (77751/250000)⟩, ⟨78, true, (155099/500000)⟩, ⟨58, true, (704633/1000000)⟩, ⟨35, true, (704633/1000000)⟩, ⟨57, true, (135939/1000000)⟩, ⟨358, true, (99977/1000000)⟩, ⟨38, true, (20047/200000)⟩, ⟨359, true, (301253/1000000)⟩, ⟨349, false, (50509331583/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨58, false, (109437/125000)⟩, ⟨35, false, (54737/62500)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 3, 4, 5, 6, 8, 9, 11, 14, 20, 24, 31, 32, 33, 47, 50, 51, 52, 54, 55, 56, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 80, 81] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [18, 23, 28, 9, 29, 10, 8], ⟨167, true, (125009/1000000)⟩⟩, ⟨.polynomial 47, [1, 25], ⟨124, true, (706577/1000000)⟩⟩, ⟨.polynomial 50, [42, 39, 9], ⟨37, true, (170099/500000)⟩⟩, ⟨.polynomial 52, [41, 5, 28], ⟨14, true, (331687/1000000)⟩⟩, ⟨.polynomial 53, [43, 40, 10], ⟨48, true, (424391/1000000)⟩⟩, ⟨.polynomial 56, [8, 39, 35], ⟨235, true, (381053/1000000)⟩⟩, ⟨.polynomial 57, [10, 39, 35], ⟨123, true, (77399/250000)⟩⟩, ⟨.polynomial 59, [40, 39, 15], ⟨129, true, (32397/100000)⟩⟩]
def state76 : List Endpoint := [⟨129, true, (32397/100000)⟩, ⟨123, true, (77399/250000)⟩, ⟨235, true, (381053/1000000)⟩, ⟨48, true, (424391/1000000)⟩, ⟨14, true, (331687/1000000)⟩, ⟨37, true, (170099/500000)⟩, ⟨124, true, (706577/1000000)⟩, ⟨167, true, (125009/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 61, [33, 32, 7], ⟨146, true, (311009/1000000)⟩⟩, ⟨.polynomial 75, [50, 34, 5, 10, 28], ⟨17, true, (4553/31250)⟩⟩, ⟨.polynomial 65, [23, 15, 25, 48, 26, 37, 30], ⟨347, true, (124427/1000000)⟩⟩, ⟨.polynomial 38, [49, 1, 36], ⟨14, true, (20731/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [33, 42, 26, 9, 7, 43, 38], ⟨478, true, (12819/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [31, 36, 41, 2, 6, 11, 5], ⟨127, true, (89373/250000)⟩⟩]
def state77 : List Endpoint := [⟨127, true, (89373/250000)⟩, ⟨478, true, (12819/100000)⟩, ⟨14, true, (20731/62500)⟩, ⟨347, true, (124427/1000000)⟩, ⟨17, true, (4553/31250)⟩, ⟨146, true, (311009/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-424391/1000000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-704633/1000000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-20731/62500),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2]), (-1,[1]), ((-381053/1000000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-706577/1000000),[])]
def factor7 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-32397/100000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-301253/1000000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-12819/100000),[])]
def factor12 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-89373/250000),[])]
def factor18 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-155099/500000),[])]
def factor19 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-311009/1000000),[])]
def factor20 : Polynomial := [(1,[5]),(-1,[3])]
def factor21 : Polynomial := [(1,[2]),(-1,[4])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[6]), (1,[1])]
def factor27 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation28
def factor28 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (0,6,4,5) [7] false
end CoordinateRelation29
def factor29 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[7]), (1,[3, 6]), (-1,[0, 6])]
namespace CoordinateRelation30
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation30
def factor30 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor31 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state77, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (424391/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((424391/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (704633/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((704633/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (20731/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((20731/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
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
  · have he := hb (⟨235, true, (381053/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((381053/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (706577/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((706577/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (32397/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((32397/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (301253/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((301253/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (12819/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((12819/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (89373/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((89373/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (155099/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((155099/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (311009/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((311009/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation28.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation28.rel.index facts true).getD [] = (CoordinateRelation28.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.rel.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,6,4,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation29.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation29.rel.index facts true).getD [] = (CoordinateRelation29.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.rel.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation30.terms (by simpa [CoordinateRelation30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.terms) hs (by decide +kernel) hr
    unfold factor30
    norm_num [CoordinateRelation30.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := p.projected_budgets.2.t2
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((65047/500000),(533157/1000000)), ((165363/1000000),(492971/1000000)), ((4409/8000),(109173/125000)), ((4409/8000),(86447/100000)), ((4409/8000),(109173/125000)), ((552689/1000000),(86447/100000)), ((165363/1000000),(443819/1000000)), ((222989/1000000),(34317/62500)), ((430499/1000000),(780893/1000000)), ((440187/1000000),(771797/1000000)), ((748137/1000000),1), ((65047/500000),(431243/1000000)), ((187191/1000000),(572771/1000000)), ((377447/500000),1)]

def box0 : Box := [((3893/31250),(270753/500000)), ((8079/62500),(494739/1000000)), ((53263/100000),(54737/62500)), ((136909/250000),(436601/500000)), ((213511/500000),(54737/62500)), ((543421/1000000),(436601/500000)), ((8079/62500),(57711/125000)), ((6797/31250),(288593/500000)), ((175471/500000),(220/251)), ((5257/12500),(390121/500000)), ((737159/1000000),1), ((3893/31250),(448811/1000000)), ((71183/500000),(31657/55000)), ((356699/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(3893/31250)⟩, ⟨1,3,true,(136909/250000)⟩, ⟨1,11,false,(448811/1000000)⟩, ⟨2,10,true,(737159/1000000)⟩, ⟨3,0,false,(270753/500000)⟩, ⟨4,11,true,(3893/31250)⟩, ⟨5,1,false,(494739/1000000)⟩, ⟨6,5,true,(543421/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((3893/31250),(270753/500000)), ((8079/62500),(494739/1000000)), ((53263/100000),(875773/1000000)), ((136909/250000),(436601/500000)), ((213511/500000),(54737/62500)), ((543421/1000000),(433123/500000)), ((8079/62500),(57711/125000)), ((27197/125000),(288593/500000)), ((175471/500000),(841509/1000000)), ((5257/12500),(7791/10000)), ((737159/1000000),1), ((3893/31250),(448811/1000000)), ((18049/100000),(574539/1000000)), ((148741/200000),1)]
def cutGroup1 : List Cut := [⟨7,12,true,(18049/100000)⟩, ⟨8,2,false,(875773/1000000)⟩, ⟨9,12,false,(574539/1000000)⟩, ⟨10,5,false,(433123/500000)⟩, ⟨10,13,true,(148741/200000)⟩, ⟨11,8,false,(841509/1000000)⟩, ⟨12,9,false,(7791/10000)⟩, ⟨13,7,true,(27197/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((3893/31250),(270753/500000)), ((8079/62500),(494739/1000000)), ((53263/100000),(875773/1000000)), ((136909/250000),(433123/500000)), ((213511/500000),(54737/62500)), ((136909/250000),(433123/500000)), ((140397/1000000),(447799/1000000)), ((27197/125000),(34897/62500)), ((85139/200000),(195697/250000)), ((217387/500000),(7791/10000)), ((737159/1000000),1), ((3893/31250),(448811/1000000)), ((18049/100000),(574539/1000000)), ((148741/200000),1)]
def cutGroup2 : List Cut := [⟨14,6,true,(140397/1000000)⟩, ⟨15,6,false,(447799/1000000)⟩, ⟨16,8,false,(195697/250000)⟩, ⟨17,8,true,(85139/200000)⟩, ⟨18,9,true,(217387/500000)⟩, ⟨19,7,false,(34897/62500)⟩, ⟨20,3,false,(433123/500000)⟩, ⟨20,5,true,(136909/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((3893/31250),(270753/500000)), ((140397/1000000),(494739/1000000)), ((26933/50000),(54663/62500)), ((136909/250000),(433009/500000)), ((136909/250000),(54663/62500)), ((136909/250000),(433009/500000)), ((140397/1000000),(447799/1000000)), ((27197/125000),(34897/62500)), ((85139/200000),(195697/250000)), ((217387/500000),(7791/10000)), ((737159/1000000),1), ((3893/31250),(448811/1000000)), ((18049/100000),(574539/1000000)), ((148741/200000),1)]
def cutGroup3 : List Cut := [⟨21,4,false,(875773/1000000)⟩, ⟨22,2,false,(54663/62500)⟩, ⟨23,4,false,(54663/62500)⟩, ⟨24,3,false,(433009/500000)⟩, ⟨25,5,false,(433009/500000)⟩, ⟨26,1,true,(140397/1000000)⟩, ⟨27,4,true,(136909/250000)⟩, ⟨28,2,true,(26933/50000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((63333/500000),(267161/500000)), ((140397/1000000),(494739/1000000)), ((136909/250000),(54663/62500)), ((548967/1000000),(433009/500000)), ((136909/250000),(54663/62500)), ((136909/250000),(433009/500000)), ((140397/1000000),(447799/1000000)), ((27197/125000),(137597/250000)), ((85139/200000),(195697/250000)), ((217387/500000),(7791/10000)), ((9269/12500),1), ((3893/31250),(2717/6250)), ((18049/100000),(574539/1000000)), ((148741/200000),1)]
def cutGroup4 : List Cut := [⟨29,7,false,(137597/250000)⟩, ⟨30,2,true,(136909/250000)⟩, ⟨0,0,true,(63333/500000)⟩, ⟨1,3,true,(548967/1000000)⟩, ⟨1,11,false,(441627/1000000)⟩, ⟨2,10,true,(9269/12500)⟩, ⟨2,11,false,(2717/6250)⟩, ⟨3,0,false,(267161/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((63333/500000),(267161/500000)), ((140397/1000000),(98711/200000)), ((136909/250000),(174843/200000)), ((548967/1000000),(433009/500000)), ((136909/250000),(54663/62500)), ((275597/500000),(108121/125000)), ((140397/1000000),(447799/1000000)), ((27197/125000),(137597/250000)), ((85139/200000),(195697/250000)), ((217387/500000),(7791/10000)), ((9269/12500),1), ((63333/500000),(2717/6250)), ((92943/500000),(114671/200000)), ((376457/500000),1)]
def cutGroup5 : List Cut := [⟨4,11,true,(63333/500000)⟩, ⟨5,1,false,(98711/200000)⟩, ⟨6,5,true,(275597/500000)⟩, ⟨7,12,true,(92943/500000)⟩, ⟨8,2,false,(174843/200000)⟩, ⟨9,12,false,(114671/200000)⟩, ⟨10,5,false,(108121/125000)⟩, ⟨10,13,true,(376457/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((63333/500000),(267161/500000)), ((140397/1000000),(98711/200000)), ((136909/250000),(174843/200000)), ((548967/1000000),(108121/125000)), ((136909/250000),(54663/62500)), ((275597/500000),(108121/125000)), ((158579/1000000),(111119/250000)), ((109833/500000),(137597/250000)), ((214131/500000),(781519/1000000)), ((6826/15625),(77279/100000)), ((9269/12500),1), ((63333/500000),(2717/6250)), ((92943/500000),(114671/200000)), ((376457/500000),1)]
def cutGroup6 : List Cut := [⟨12,9,false,(77279/100000)⟩, ⟨13,7,true,(109833/500000)⟩, ⟨14,6,true,(158579/1000000)⟩, ⟨15,6,false,(111119/250000)⟩, ⟨16,8,false,(781519/1000000)⟩, ⟨17,8,true,(214131/500000)⟩, ⟨18,9,true,(6826/15625)⟩, ⟨20,3,false,(108121/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((63367/500000),(267161/500000)), ((158579/1000000),(98711/200000)), ((136909/250000),(109253/125000)), ((548967/1000000),(864853/1000000)), ((136909/250000),(109253/125000)), ((275597/500000),(864853/1000000)), ((158579/1000000),(111119/250000)), ((109833/500000),(137597/250000)), ((214131/500000),(781519/1000000)), ((6826/15625),(77279/100000)), ((9269/12500),1), ((63367/500000),(2717/6250)), ((92943/500000),(114671/200000)), ((376457/500000),1)]
def cutGroup7 : List Cut := [⟨21,4,false,(174843/200000)⟩, ⟨31,0,true,(63367/500000)⟩, ⟨32,11,true,(63367/500000)⟩, ⟨22,2,false,(109253/125000)⟩, ⟨23,4,false,(109253/125000)⟩, ⟨24,3,false,(864853/1000000)⟩, ⟨25,5,false,(864853/1000000)⟩, ⟨26,1,true,(158579/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((129989/1000000),(533157/1000000)), ((158579/1000000),(98711/200000)), ((548967/1000000),(109253/125000)), ((4409/8000),(864853/1000000)), ((548967/1000000),(109253/125000)), ((275597/500000),(864853/1000000)), ((158579/1000000),(111119/250000)), ((109833/500000),(54947/100000)), ((214131/500000),(781519/1000000)), ((6826/15625),(77279/100000)), ((748137/1000000),1), ((63367/500000),(431243/1000000)), ((92943/500000),(114671/200000)), ((376457/500000),1)]
def cutGroup8 : List Cut := [⟨27,4,true,(548967/1000000)⟩, ⟨29,7,false,(54947/100000)⟩, ⟨30,2,true,(548967/1000000)⟩, ⟨0,0,true,(129989/1000000)⟩, ⟨1,3,true,(4409/8000)⟩, ⟨2,10,true,(748137/1000000)⟩, ⟨2,11,false,(431243/1000000)⟩, ⟨3,0,false,(533157/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((129989/1000000),(533157/1000000)), ((158579/1000000),(492971/1000000)), ((548967/1000000),(436723/500000)), ((4409/8000),(864853/1000000)), ((548967/1000000),(109253/125000)), ((552689/1000000),(216149/250000)), ((158579/1000000),(111119/250000)), ((109833/500000),(54947/100000)), ((214131/500000),(781519/1000000)), ((6826/15625),(77279/100000)), ((748137/1000000),1), ((129989/1000000),(431243/1000000)), ((187191/1000000),(572771/1000000)), ((377447/500000),1)]
def cutGroup9 : List Cut := [⟨4,11,true,(129989/1000000)⟩, ⟨5,1,false,(492971/1000000)⟩, ⟨6,5,true,(552689/1000000)⟩, ⟨7,12,true,(187191/1000000)⟩, ⟨8,2,false,(436723/500000)⟩, ⟨9,12,false,(572771/1000000)⟩, ⟨10,5,false,(216149/250000)⟩, ⟨10,13,true,(377447/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((129989/1000000),(533157/1000000)), ((158579/1000000),(492971/1000000)), ((548967/1000000),(436723/500000)), ((4409/8000),(216149/250000)), ((548967/1000000),(109253/125000)), ((552689/1000000),(216149/250000)), ((165363/1000000),(443819/1000000)), ((222989/1000000),(54947/100000)), ((430499/1000000),(780893/1000000)), ((440187/1000000),(771797/1000000)), ((748137/1000000),1), ((129989/1000000),(431243/1000000)), ((187191/1000000),(572771/1000000)), ((377447/500000),1)]
def cutGroup10 : List Cut := [⟨12,9,false,(771797/1000000)⟩, ⟨13,7,true,(222989/1000000)⟩, ⟨14,6,true,(165363/1000000)⟩, ⟨15,6,false,(443819/1000000)⟩, ⟨16,8,false,(780893/1000000)⟩, ⟨17,8,true,(430499/1000000)⟩, ⟨18,9,true,(440187/1000000)⟩, ⟨20,3,false,(216149/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((65047/500000),(533157/1000000)), ((165363/1000000),(492971/1000000)), ((548967/1000000),(109173/125000)), ((4409/8000),(86447/100000)), ((548967/1000000),(109173/125000)), ((552689/1000000),(86447/100000)), ((165363/1000000),(443819/1000000)), ((222989/1000000),(54947/100000)), ((430499/1000000),(780893/1000000)), ((440187/1000000),(771797/1000000)), ((748137/1000000),1), ((65047/500000),(431243/1000000)), ((187191/1000000),(572771/1000000)), ((377447/500000),1)]
def cutGroup11 : List Cut := [⟨21,4,false,(436723/500000)⟩, ⟨31,0,true,(65047/500000)⟩, ⟨32,11,true,(65047/500000)⟩, ⟨22,2,false,(109173/125000)⟩, ⟨23,4,false,(109173/125000)⟩, ⟨24,3,false,(86447/100000)⟩, ⟨25,5,false,(86447/100000)⟩, ⟨26,1,true,(165363/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨27,4,true,(4409/8000)⟩, ⟨29,7,false,(34317/62500)⟩, ⟨30,2,true,(4409/8000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state77, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hHQR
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
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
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
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  exact coordinate_bounds p hbox hs hstate77


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (5,6,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,2,9) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-148325044863/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((24548062457/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-162994255737/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-4934995339/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,6,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((2960897751/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-53653/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-730716771/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,1,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-4329098823/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-36749950997/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((11221536697/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (6,8,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (5,6,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,9) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht10 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (0,4,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb20 := (Bracket.fact (0,4,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb21 := (Bracket.fact (2,5,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨146, false, (641481/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (5005662157/8000000000)⟩, ⟨135, false, (109173/125000)⟩, ⟨349, false, (38174251249/50000000000)⟩, ⟨134, false, (86447/100000)⟩, ⟨129, false, (280977853/500000000)⟩, ⟨125, false, (82182662611/100000000000)⟩, ⟨249, false, (1645214087/2000000000)⟩, ⟨124, false, (86447/100000)⟩, ⟨245, false, (2488135671/4000000000)⟩, ⟨123, false, (61206291387/100000000000)⟩, ⟨235, false, (708021/1000000)⟩, ⟨234, false, (61206291387/100000000000)⟩, ⟨58, false, (434953/500000)⟩, ⟨48, false, (91797/125000)⟩, ⟨14, false, (91797/125000)⟩, ⟨45, false, (5102922321/8000000000)⟩, ⟨39, false, (417138026189/500000000000)⟩, ⟨13, false, (10021753881/15625000000)⟩, ⟨35, false, (109173/125000)⟩, ⟨29, false, (2677584643/5000000000)⟩, ⟨27, false, (533981168641/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13553/100000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (4409/8000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (17228844607/31250000000)⟩, ⟨345, true, (15827/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (189284707009/500000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (2897077679/8000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,6) true (641481/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((641481/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (5005662157/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((5005662157/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (109173/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((109173/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (38174251249/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((38174251249/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (86447/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((86447/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (280977853/500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((280977853/500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (82182662611/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((82182662611/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (1645214087/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((1645214087/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (86447/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((86447/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (2488135671/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((2488135671/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (61206291387/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((61206291387/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (708021/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((708021/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (61206291387/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((61206291387/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (434953/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((434953/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (91797/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((91797/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (91797/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((91797/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (5102922321/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((5102922321/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (417138026189/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((417138026189/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (10021753881/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((10021753881/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (109173/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((109173/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (2677584643/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((2677584643/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (533981168641/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((533981168641/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (13553/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-13553/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (4409/8000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-4409/8000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (17228844607/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-17228844607/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (15827/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-15827/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (189284707009/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-189284707009/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (2897077679/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-2897077679/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (-1,[46, 58]), (1,[48, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(1,[256, 39]), (-1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 4 3 5 6 7
def clause : Clause := [[(-1,[356, 47]), (-1,[567, 34]), (1,[367, 45]), (-1,[357, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 1 0 3 5 9
def clause : Clause := [[(-1,[35, 129]), (-1,[359, 12]), (-1,[59, 123]), (1,[39, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 8 3 5 1 9
def clause : Clause := [[(1,[135, 289]), (-1,[159, 238]), (-1,[139, 258]), (-1,[359, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 9 0 6 7 8
def clause : Clause := [[(-1,[67, 289]), (1,[678, 29]), (-1,[78, 269]), (-1,[68, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 7 2 4 1 9
def clause : Clause := [[(-1,[124, 379]), (-1,[149, 237]), (-1,[129, 347]), (1,[249, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.supportPent (1,9,5,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (-1,[469, 12]), (1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 0 4 5 6 7 8
def clause : Clause := [[(-1,[567, 48]), (1,[678, 45]), (-1,[578, 46]), (-1,[568, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 2 7 3 5 1 9
def clause : Clause := [[(1,[135, 279]), (-1,[159, 237]), (-1,[139, 257]), (-1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,7,2) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C51.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C52.terms (by
      have hS := p.triangle_spread (i := 3) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C53.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [81, 69, 80, 71, 18], ⟨15, true, (6779/62500)⟩⟩, ⟨.polynomial 1, [79, 68, 77, 73, 16], ⟨56, true, (61609/500000)⟩⟩, ⟨.polynomial 2, [62, 53, 61, 57, 8], ⟨246, true, (6441/40000)⟩⟩, ⟨.polynomial 3, [92, 47, 84, 64, 15], ⟨38, true, (51687/500000)⟩⟩, ⟨.polynomial 4, [67, 52, 65, 53, 6], ⟨234, true, (30853/250000)⟩⟩, ⟨.polynomial 4, [68, 53, 66, 54, 18], ⟨138, true, (126163/1000000)⟩⟩, ⟨.polynomial 5, [88, 40, 81, 55, 22], ⟨347, true, (57839/500000)⟩⟩, ⟨.polynomial 6, [67, 40, 4, 41, 7], ⟨247, true, (61979/500000)⟩⟩]
def state0 : List Endpoint := [⟨247, true, (61979/500000)⟩, ⟨347, true, (57839/500000)⟩, ⟨138, true, (126163/1000000)⟩, ⟨234, true, (30853/250000)⟩, ⟨38, true, (51687/500000)⟩, ⟨246, true, (6441/40000)⟩, ⟨56, true, (61609/500000)⟩, ⟨15, true, (6779/62500)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [95, 53, 89, 65, 20], ⟨57, true, (25561/200000)⟩⟩, ⟨.polynomial 8, [90, 39, 8, 52, 12], ⟨59, true, (108547/1000000)⟩⟩, ⟨.polynomial 9, [74, 40, 68, 53, 13], ⟨259, true, (150641/1000000)⟩⟩, ⟨.polynomial 10, [91, 41, 80, 58, 12], ⟨15, true, (55943/500000)⟩⟩, ⟨.polynomial 11, [75, 42, 65, 59, 19], ⟨139, true, (13667/62500)⟩⟩, ⟨.polynomial 12, [73, 43, 66, 52, 20], ⟨149, true, (24909/200000)⟩⟩, ⟨.polynomial 13, [10, 51, 86, 62, 29], ⟨358, true, (100977/1000000)⟩⟩, ⟨.polynomial 14, [43, 104, 66, 96, 4, 94, 33], ⟨256, true, (52261/500000)⟩⟩]
def state1 : List Endpoint := [⟨256, true, (52261/500000)⟩, ⟨358, true, (100977/1000000)⟩, ⟨149, true, (24909/200000)⟩, ⟨139, true, (13667/62500)⟩, ⟨15, true, (55943/500000)⟩, ⟨259, true, (150641/1000000)⟩, ⟨59, true, (108547/1000000)⟩, ⟨57, true, (25561/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [80, 91, 61, 104, 73, 98, 33], ⟨237, true, (67077/500000)⟩⟩, ⟨.polynomial 16, [72, 90, 68, 94, 70, 93, 40], ⟨169, true, (112813/1000000)⟩⟩, ⟨.polynomial 17, [64, 93, 47, 100, 63, 94, 35], ⟨367, true, (21407/200000)⟩⟩, ⟨.polynomial 18, [96, 76, 53, 106, 94, 77, 29], ⟨17, true, (70013/500000)⟩⟩, ⟨.polynomial 19, [55, 77, 53, 78, 54, 4, 30], ⟨167, true, (113939/1000000)⟩⟩, ⟨.polynomial 20, [102, 74, 64, 107, 11, 84, 28], ⟨39, true, (304027/1000000)⟩⟩, ⟨.polynomial 21, [69, 73, 52, 84, 65, 77, 23], ⟨256, true, (124421/1000000)⟩⟩, ⟨.polynomial 22, [66, 107, 13, 6, 1, 80, 43], ⟨279, true, (34543/250000)⟩⟩]
def state2 : List Endpoint := [⟨279, true, (34543/250000)⟩, ⟨256, true, (124421/1000000)⟩, ⟨39, true, (304027/1000000)⟩, ⟨167, true, (113939/1000000)⟩, ⟨17, true, (70013/500000)⟩, ⟨367, true, (21407/200000)⟩, ⟨169, true, (112813/1000000)⟩, ⟨237, true, (67077/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [54, 85, 11, 80, 67, 78, 27], ⟨289, true, (84441/500000)⟩⟩, ⟨.polynomial 24, [93, 0, 90, 76, 92, 1, 46], ⟨678, true, (6361/62500)⟩⟩, ⟨.polynomial 25, [102, 20, 93, 75, 100, 68, 45], ⟨468, true, (138687/1000000)⟩⟩, ⟨.polynomial 26, [87, 67, 13, 10, 80, 20, 35], ⟨137, true, (27601/200000)⟩⟩, ⟨.polynomial 27, [88, 54, 14, 85, 81, 66, 36], ⟨157, true, (124083/1000000)⟩⟩, ⟨.polynomial 28, [24, 11, 78, 80, 92, 61, 38], ⟨369, true, (165461/1000000)⟩⟩, ⟨.polynomial 29, [111, 54, 18, 70, 110, 56, 33], ⟨79, true, (115521/1000000)⟩⟩, ⟨.polynomial 30, [116, 107, 28], ⟨24, true, (13881/40000)⟩⟩]
def state3 : List Endpoint := [⟨24, true, (13881/40000)⟩, ⟨79, true, (115521/1000000)⟩, ⟨369, true, (165461/1000000)⟩, ⟨157, true, (124083/1000000)⟩, ⟨137, true, (27601/200000)⟩, ⟨468, true, (138687/1000000)⟩, ⟨678, true, (6361/62500)⟩, ⟨289, true, (84441/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨24, true, (13881/40000)⟩, ⟨79, true, (115521/1000000)⟩, ⟨369, true, (165461/1000000)⟩, ⟨157, true, (124083/1000000)⟩, ⟨137, true, (27601/200000)⟩, ⟨468, true, (138687/1000000)⟩, ⟨678, true, (6361/62500)⟩, ⟨279, true, (34543/250000)⟩, ⟨256, true, (124421/1000000)⟩, ⟨167, true, (113939/1000000)⟩, ⟨17, true, (70013/500000)⟩, ⟨367, true, (21407/200000)⟩, ⟨169, true, (112813/1000000)⟩, ⟨237, true, (67077/500000)⟩, ⟨358, true, (100977/1000000)⟩, ⟨149, true, (24909/200000)⟩, ⟨139, true, (13667/62500)⟩, ⟨259, true, (150641/1000000)⟩, ⟨59, true, (108547/1000000)⟩, ⟨57, true, (25561/200000)⟩, ⟨247, true, (61979/500000)⟩, ⟨347, true, (57839/500000)⟩, ⟨138, true, (126163/1000000)⟩, ⟨246, true, (6441/40000)⟩, ⟨56, true, (61609/500000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (109173/125000)⟩, ⟨349, false, (38174251249/50000000000)⟩, ⟨134, false, (86447/100000)⟩, ⟨129, false, (280977853/500000000)⟩, ⟨125, false, (82182662611/100000000000)⟩, ⟨249, false, (1645214087/2000000000)⟩, ⟨124, false, (86447/100000)⟩, ⟨245, false, (2488135671/4000000000)⟩, ⟨123, false, (61206291387/100000000000)⟩, ⟨235, false, (708021/1000000)⟩, ⟨58, false, (434953/500000)⟩, ⟨48, false, (91797/125000)⟩, ⟨14, false, (91797/125000)⟩, ⟨45, false, (5102922321/8000000000)⟩, ⟨13, false, (10021753881/15625000000)⟩, ⟨35, false, (109173/125000)⟩, ⟨29, false, (2677584643/5000000000)⟩, ⟨27, false, (533981168641/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13553/100000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4409/8000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (17228844607/31250000000)⟩, ⟨345, true, (15827/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 24, 25, 26, 29, 30, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 51, 52, 53, 54, 55, 57, 59, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 77, 79, 80, 81, 82, 83, 84, 87, 89, 92, 93, 98, 99, 100, 101, 102, 104, 107, 108, 111, 112, 113, 115, 117, 118, 121] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [83, 24, 8], ⟨25, true, (340639/1000000)⟩⟩, ⟨.polynomial 32, [42, 20, 61], ⟨37, false, (652579/1000000)⟩⟩, ⟨.polynomial 33, [81, 75, 13], ⟨37, true, (58607/200000)⟩⟩, ⟨.polynomial 34, [82, 74, 5], ⟨39, true, (351461/1000000)⟩⟩, ⟨.polynomial 35, [81, 23, 58], ⟨45, true, (62761/200000)⟩⟩, ⟨.polynomial 36, [82, 15, 56], ⟨14, true, (163013/500000)⟩⟩, ⟨.polynomial 37, [84, 78, 11], ⟨48, true, (324687/1000000)⟩⟩, ⟨.polynomial 38, [84, 8, 55], ⟨49, true, (301521/1000000)⟩⟩]
def state4 : List Endpoint := [⟨49, true, (301521/1000000)⟩, ⟨48, true, (324687/1000000)⟩, ⟨14, true, (163013/500000)⟩, ⟨45, true, (62761/200000)⟩, ⟨39, true, (351461/1000000)⟩, ⟨37, true, (58607/200000)⟩, ⟨37, false, (652579/1000000)⟩, ⟨25, true, (340639/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [81, 80, 14], ⟨78, true, (8993/31250)⟩⟩, ⟨.polynomial 40, [22, 77, 69], ⟨235, true, (160077/500000)⟩⟩, ⟨.polynomial 41, [42, 30, 61], ⟨127, false, (80939/125000)⟩⟩, ⟨.polynomial 42, [31, 18, 59], ⟨249, true, (35513/100000)⟩⟩, ⟨.polynomial 43, [79, 78, 21], ⟨127, true, (299939/1000000)⟩⟩, ⟨.polynomial 44, [80, 78, 25], ⟨129, true, (298813/1000000)⟩⟩, ⟨.polynomial 45, [35, 70, 62], ⟨349, true, (150839/500000)⟩⟩, ⟨.polynomial 46, [66, 65, 24], ⟨146, true, (299939/1000000)⟩⟩]
def state5 : List Endpoint := [⟨146, true, (299939/1000000)⟩, ⟨349, true, (150839/500000)⟩, ⟨129, true, (298813/1000000)⟩, ⟨127, true, (299939/1000000)⟩, ⟨249, true, (35513/100000)⟩, ⟨127, false, (80939/125000)⟩, ⟨235, true, (160077/500000)⟩, ⟨78, true, (8993/31250)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [10, 55], ⟨15, true, (6137/50000)⟩⟩, ⟨.polynomial 48, [7, 50], ⟨234, true, (31371/250000)⟩⟩, ⟨.polynomial 49, [4, 7], ⟨179, true, (54839/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [62, 85, 92, 102, 93, 5, 0], ⟨169, true, (131749/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [62, 85, 91, 103, 101, 10, 79], ⟨356, true, (358217/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [63, 86, 92, 104, 18, 34, 77], ⟨367, true, (26977/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [63, 1, 46, 101, 15, 84, 75], ⟨468, true, (94013/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [64, 2, 47, 102, 99, 37], ⟨568, true, (37361/125000)⟩⟩]
def state6 : List Endpoint := [⟨568, true, (37361/125000)⟩, ⟨468, true, (94013/500000)⟩, ⟨367, true, (26977/200000)⟩, ⟨356, true, (358217/1000000)⟩, ⟨169, true, (131749/1000000)⟩, ⟨179, true, (54839/500000)⟩, ⟨234, true, (31371/250000)⟩, ⟨15, true, (6137/50000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [64, 82, 99, 103, 15, 81, 69], ⟨678, true, (121241/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [23, 3, 98, 104, 8, 86, 28], ⟨156, true, (183981/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [64, 77, 36, 103, 26, 95], ⟨247, true, (131833/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [64, 4, 99, 105, 22, 103], ⟨56, true, (63813/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [64, 4, 100, 0, 113, 18, 98], ⟨236, true, (29321/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [65, 75, 20, 48, 114, 19, 99], ⟨237, true, (33629/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [65, 90, 98, 0, 115, 71], ⟨37, false, (631727/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [66, 91, 99, 1, 30, 112], ⟨57, true, (135901/1000000)⟩⟩]
def state7 : List Endpoint := [⟨57, true, (135901/1000000)⟩, ⟨37, false, (631727/1000000)⟩, ⟨237, true, (33629/200000)⟩, ⟨236, true, (29321/250000)⟩, ⟨56, true, (63813/500000)⟩, ⟨247, true, (131833/1000000)⟩, ⟨156, true, (183981/1000000)⟩, ⟨678, true, (121241/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [67, 92, 100, 2, 18, 48, 79], ⟨179, true, (136541/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [67, 91, 100, 4, 50, 92, 80], ⟨569, true, (6501/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [67, 88, 102, 7, 116, 26, 52], ⟨79, true, (81441/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [68, 89, 103, 8, 100, 84, 1], ⟨679, true, (64327/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [68, 20, 103, 59, 106, 98, 58], ⟨368, true, (99177/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [69, 88, 24, 10, 54, 89, 84], ⟨579, true, (99201/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [67, 18, 103, 105, 107, 26], ⟨246, true, (21703/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [68, 19, 104, 106, 21, 102, 24], ⟨346, true, (56279/250000)⟩⟩]
def state8 : List Endpoint := [⟨346, true, (56279/250000)⟩, ⟨246, true, (21703/125000)⟩, ⟨579, true, (99201/1000000)⟩, ⟨368, true, (99177/1000000)⟩, ⟨679, true, (64327/500000)⟩, ⟨79, true, (81441/500000)⟩, ⟨569, true, (6501/50000)⟩, ⟨179, true, (136541/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨346, true, (56279/250000)⟩, ⟨246, true, (21703/125000)⟩, ⟨579, true, (99201/1000000)⟩, ⟨368, true, (99177/1000000)⟩, ⟨679, true, (64327/500000)⟩, ⟨79, true, (81441/500000)⟩, ⟨179, true, (136541/1000000)⟩, ⟨57, true, (135901/1000000)⟩, ⟨37, false, (631727/1000000)⟩, ⟨237, true, (33629/200000)⟩, ⟨236, true, (29321/250000)⟩, ⟨56, true, (63813/500000)⟩, ⟨156, true, (183981/1000000)⟩, ⟨678, true, (121241/1000000)⟩, ⟨468, true, (94013/500000)⟩, ⟨367, true, (26977/200000)⟩, ⟨169, true, (131749/1000000)⟩, ⟨15, true, (6137/50000)⟩, ⟨146, true, (299939/1000000)⟩, ⟨14, true, (163013/500000)⟩, ⟨39, true, (351461/1000000)⟩, ⟨157, true, (124083/1000000)⟩, ⟨137, true, (27601/200000)⟩, ⟨256, true, (124421/1000000)⟩, ⟨358, true, (100977/1000000)⟩, ⟨149, true, (24909/200000)⟩, ⟨347, true, (57839/500000)⟩, ⟨138, true, (126163/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (109173/125000)⟩, ⟨349, false, (38174251249/50000000000)⟩, ⟨134, false, (86447/100000)⟩, ⟨129, false, (280977853/500000000)⟩, ⟨125, false, (82182662611/100000000000)⟩, ⟨249, false, (1645214087/2000000000)⟩, ⟨124, false, (86447/100000)⟩, ⟨245, false, (2488135671/4000000000)⟩, ⟨235, false, (708021/1000000)⟩, ⟨58, false, (434953/500000)⟩, ⟨48, false, (91797/125000)⟩, ⟨45, false, (5102922321/8000000000)⟩, ⟨13, false, (10021753881/15625000000)⟩, ⟨35, false, (109173/125000)⟩, ⟨29, false, (2677584643/5000000000)⟩, ⟨27, false, (533981168641/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13553/100000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4409/8000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (17228844607/31250000000)⟩, ⟨345, true, (15827/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 20, 23, 24, 34, 36, 43, 44, 48, 54, 55, 61, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 112, 113, 114, 115, 117, 118, 119, 120, 123, 124, 125] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [32, 16, 64, 65, 35, 25], ⟨146, false, (557731/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [33, 17, 65, 66, 67, 22, 3], ⟨567, true, (9917/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [33, 53, 24, 28, 60, 54, 50], ⟨579, true, (113009/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [33, 52, 59, 29, 79, 22, 74], ⟨17, true, (144041/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [34, 53, 60, 30, 14, 5, 68], ⟨267, true, (52889/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [35, 54, 61, 31, 62, 23, 21], ⟨167, true, (62039/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [5, 0, 56, 57, 68, 6], ⟨347, true, (32367/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [6, 1, 57, 58, 68, 34, 10], ⟨378, true, (99559/1000000)⟩⟩]
def state9 : List Endpoint := [⟨378, true, (99559/1000000)⟩, ⟨347, true, (32367/250000)⟩, ⟨167, true, (62039/500000)⟩, ⟨267, true, (52889/500000)⟩, ⟨17, true, (144041/1000000)⟩, ⟨579, true, (113009/1000000)⟩, ⟨567, true, (9917/100000)⟩, ⟨146, false, (557731/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [75, 40], ⟨249, true, (24487/62500)⟩⟩, ⟨.polynomial 51, [79, 7], ⟨35, true, (34951/50000)⟩⟩, ⟨.polynomial 52, [80, 8], ⟨58, true, (34951/50000)⟩⟩, ⟨.polynomial 53, [6, 61], ⟨124, true, (176407/250000)⟩⟩, ⟨.polynomial 54, [89, 23, 35], ⟨25, true, (345047/1000000)⟩⟩, ⟨.polynomial 55, [90, 83, 8], ⟨27, true, (145889/500000)⟩⟩, ⟨.polynomial 56, [89, 84, 29], ⟨37, true, (64177/200000)⟩⟩, ⟨.polynomial 57, [88, 22, 69], ⟨45, true, (321901/1000000)⟩⟩]
def state10 : List Endpoint := [⟨45, true, (321901/1000000)⟩, ⟨37, true, (64177/200000)⟩, ⟨27, true, (145889/500000)⟩, ⟨25, true, (345047/1000000)⟩, ⟨124, true, (176407/250000)⟩, ⟨58, true, (34951/50000)⟩, ⟨35, true, (34951/50000)⟩, ⟨249, true, (24487/62500)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 58, [89, 12, 67], ⟨14, true, (330041/1000000)⟩⟩, ⟨.polynomial 59, [91, 86, 31], ⟨48, true, (187013/500000)⟩⟩, ⟨.polynomial 60, [91, 23, 67], ⟨49, true, (174441/500000)⟩⟩, ⟨.polynomial 61, [89, 88, 32], ⟨78, true, (307241/1000000)⟩⟩, ⟨.polynomial 62, [29, 86, 79], ⟨235, true, (70829/200000)⟩⟩, ⟨.polynomial 63, [31, 86, 78], ⟨123, true, (75821/250000)⟩⟩, ⟨.polynomial 64, [45, 87, 34], ⟨125, true, (200701/500000)⟩⟩, ⟨.polynomial 65, [88, 87, 39], ⟨129, true, (317749/1000000)⟩⟩]
def state11 : List Endpoint := [⟨129, true, (317749/1000000)⟩, ⟨125, true, (200701/500000)⟩, ⟨123, true, (75821/250000)⟩, ⟨235, true, (70829/200000)⟩, ⟨78, true, (307241/1000000)⟩, ⟨49, true, (174441/500000)⟩, ⟨48, true, (187013/500000)⟩, ⟨14, true, (330041/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 66, [17, 80, 73], ⟨349, true, (78867/250000)⟩⟩, ⟨.polynomial 67, [84, 81, 22], ⟨359, true, (299009/1000000)⟩⟩, ⟨.polynomial 68, [77, 76, 20], ⟨146, true, (155039/500000)⟩⟩, ⟨.polynomial 69, [77, 76, 31], ⟨469, true, (157327/500000)⟩⟩, ⟨.polynomial 1, [12, 97, 102, 17, 67], ⟨56, true, (129287/1000000)⟩⟩, ⟨.polynomial 2, [17, 93, 20, 94, 61], ⟨246, true, (36323/200000)⟩⟩, ⟨.polynomial 3, [109, 54, 20, 98, 67], ⟨38, true, (105081/1000000)⟩⟩, ⟨.polynomial 6, [19, 81, 1, 82, 30], ⟨247, true, (29589/200000)⟩⟩]
def state12 : List Endpoint := [⟨247, true, (29589/200000)⟩, ⟨38, true, (105081/1000000)⟩, ⟨246, true, (36323/200000)⟩, ⟨56, true, (129287/1000000)⟩, ⟨469, true, (157327/500000)⟩, ⟨146, true, (155039/500000)⟩, ⟨359, true, (299009/1000000)⟩, ⟨349, true, (78867/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 7, [19, 91, 22, 98, 69], ⟨57, true, (6857/50000)⟩⟩, ⟨.polynomial 8, [23, 81, 50, 7, 62], ⟨59, true, (58227/500000)⟩⟩, ⟨.polynomial 11, [12, 82, 10, 94, 67], ⟨139, true, (49481/200000)⟩⟩, ⟨.polynomial 12, [23, 83, 11, 90, 68], ⟨149, true, (132251/1000000)⟩⟩, ⟨.polynomial 13, [5, 89, 25, 97, 75], ⟨358, true, (101829/1000000)⟩⟩, ⟨.polynomial 16, [102, 18, 101, 20, 13, 111, 82], ⟨169, true, (67167/500000)⟩⟩, ⟨.polynomial 18, [21, 104, 89, 25, 111, 15, 74], ⟨17, true, (32189/200000)⟩⟩, ⟨.polynomial 19, [12, 105, 89, 16, 90, 62, 75], ⟨167, true, (4999/40000)⟩⟩]
def state13 : List Endpoint := [⟨167, true, (4999/40000)⟩, ⟨17, true, (32189/200000)⟩, ⟨169, true, (67167/500000)⟩, ⟨358, true, (101829/1000000)⟩, ⟨149, true, (132251/1000000)⟩, ⟨139, true, (49481/200000)⟩, ⟨59, true, (58227/500000)⟩, ⟨57, true, (6857/50000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨167, true, (4999/40000)⟩, ⟨17, true, (32189/200000)⟩, ⟨169, true, (67167/500000)⟩, ⟨358, true, (101829/1000000)⟩, ⟨149, true, (132251/1000000)⟩, ⟨139, true, (49481/200000)⟩, ⟨59, true, (58227/500000)⟩, ⟨57, true, (6857/50000)⟩, ⟨247, true, (29589/200000)⟩, ⟨56, true, (129287/1000000)⟩, ⟨469, true, (157327/500000)⟩, ⟨359, true, (299009/1000000)⟩, ⟨349, true, (78867/250000)⟩, ⟨129, true, (317749/1000000)⟩, ⟨123, true, (75821/250000)⟩, ⟨235, true, (70829/200000)⟩, ⟨78, true, (307241/1000000)⟩, ⟨49, true, (174441/500000)⟩, ⟨48, true, (187013/500000)⟩, ⟨37, true, (64177/200000)⟩, ⟨27, true, (145889/500000)⟩, ⟨124, true, (176407/250000)⟩, ⟨58, true, (34951/50000)⟩, ⟨35, true, (34951/50000)⟩, ⟨378, true, (99559/1000000)⟩, ⟨347, true, (32367/250000)⟩, ⟨267, true, (52889/500000)⟩, ⟨579, true, (113009/1000000)⟩, ⟨179, true, (136541/1000000)⟩, ⟨37, false, (631727/1000000)⟩, ⟨237, true, (33629/200000)⟩, ⟨236, true, (29321/250000)⟩, ⟨39, true, (351461/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (109173/125000)⟩, ⟨349, false, (38174251249/50000000000)⟩, ⟨134, false, (86447/100000)⟩, ⟨129, false, (280977853/500000000)⟩, ⟨125, false, (82182662611/100000000000)⟩, ⟨249, false, (1645214087/2000000000)⟩, ⟨124, false, (86447/100000)⟩, ⟨245, false, (2488135671/4000000000)⟩, ⟨235, false, (708021/1000000)⟩, ⟨58, false, (434953/500000)⟩, ⟨48, false, (91797/125000)⟩, ⟨45, false, (5102922321/8000000000)⟩, ⟨13, false, (10021753881/15625000000)⟩, ⟨35, false, (109173/125000)⟩, ⟨29, false, (2677584643/5000000000)⟩, ⟨27, false, (533981168641/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13553/100000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4409/8000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (17228844607/31250000000)⟩, ⟨345, true, (15827/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 14, 15, 16, 18, 19, 20, 21, 22, 25, 26, 28, 29, 30, 32, 33, 35, 37, 46, 48, 49, 50, 60, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 70, [76, 13, 10, 79, 17, 68, 40], ⟨69, true, (105567/1000000)⟩⟩, ⟨.polynomial 21, [64, 68, 53, 32, 12, 69, 34], ⟨256, true, (130391/1000000)⟩⟩, ⟨.polynomial 22, [13, 22, 8, 32, 34, 71, 49], ⟨279, true, (19967/125000)⟩⟩, ⟨.polynomial 26, [24, 63, 7, 33, 16, 28, 42], ⟨137, true, (156817/1000000)⟩⟩, ⟨.polynomial 27, [25, 31, 8, 73, 17, 62, 43], ⟨157, true, (147813/1000000)⟩⟩, ⟨.polynomial 31, [83, 14, 3], ⟨25, true, (176339/500000)⟩⟩, ⟨.polynomial 71, [84, 5, 73], ⟨29, true, (291567/1000000)⟩⟩, ⟨.polynomial 35, [82, 14, 65], ⟨45, true, (16157/50000)⟩⟩]
def state14 : List Endpoint := [⟨45, true, (16157/50000)⟩, ⟨29, true, (291567/1000000)⟩, ⟨25, true, (176339/500000)⟩, ⟨157, true, (147813/1000000)⟩, ⟨137, true, (156817/1000000)⟩, ⟨279, true, (19967/125000)⟩, ⟨256, true, (130391/1000000)⟩, ⟨69, true, (105567/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 36, [83, 9, 63], ⟨14, true, (69389/200000)⟩⟩, ⟨.polynomial 42, [17, 6, 62], ⟨249, true, (400681/1000000)⟩⟩, ⟨.polynomial 44, [78, 77, 12], ⟨129, true, (160167/500000)⟩⟩, ⟨.polynomial 46, [66, 65, 11], ⟨146, true, (12439/40000)⟩⟩, ⟨.polynomial 47, [3, 57], ⟨15, true, (16327/125000)⟩⟩, ⟨.polynomial 48, [28, 54], ⟨234, true, (138807/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [63, 40, 86, 92, 87, 3, 42], ⟨169, true, (8761/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [63, 82, 14, 93, 38, 30, 26], ⟨356, true, (75869/200000)⟩⟩]
def state15 : List Endpoint := [⟨356, true, (75869/200000)⟩, ⟨169, true, (8761/62500)⟩, ⟨234, true, (138807/1000000)⟩, ⟨15, true, (16327/125000)⟩, ⟨146, true, (12439/40000)⟩, ⟨129, true, (160167/500000)⟩, ⟨249, true, (400681/1000000)⟩, ⟨14, true, (69389/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [64, 83, 15, 94, 35, 46, 76], ⟨367, true, (36847/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [64, 1, 26, 94, 35, 81, 74], ⟨468, true, (10753/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [65, 2, 27, 95, 40, 21], ⟨568, true, (63737/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [65, 80, 93, 96, 35, 43, 69], ⟨678, true, (25003/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [49, 3, 92, 97, 7, 83, 15], ⟨156, true, (195053/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [50, 4, 93, 98, 27, 32, 48], ⟨569, true, (70597/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [66, 4, 93, 98, 14, 44], ⟨56, true, (32361/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [66, 4, 94, 0, 103, 38, 93], ⟨236, true, (60459/500000)⟩⟩]
def state16 : List Endpoint := [⟨236, true, (60459/500000)⟩, ⟨56, true, (32361/250000)⟩, ⟨569, true, (70597/500000)⟩, ⟨156, true, (195053/1000000)⟩, ⟨678, true, (25003/200000)⟩, ⟨568, true, (63737/200000)⟩, ⟨468, true, (10753/50000)⟩, ⟨367, true, (36847/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [67, 75, 40, 31, 104, 39, 94], ⟨237, true, (185233/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [67, 87, 94, 0, 19, 48], ⟨57, true, (69071/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [68, 88, 95, 1, 15, 31, 78], ⟨179, true, (71571/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [68, 85, 96, 35, 20, 44, 33], ⟨79, true, (35477/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [69, 86, 97, 36, 95, 38, 6], ⟨679, true, (137601/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [66, 14, 96, 97, 50, 19], ⟨246, true, (91543/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [67, 15, 97, 98, 16, 95, 42], ⟨346, true, (236311/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [68, 16, 98, 99, 71, 35], ⟨146, false, (69557/125000)⟩⟩]
def state17 : List Endpoint := [⟨146, false, (69557/125000)⟩, ⟨346, true, (236311/1000000)⟩, ⟨246, true, (91543/500000)⟩, ⟨679, true, (137601/1000000)⟩, ⟨79, true, (35477/200000)⟩, ⟨179, true, (71571/500000)⟩, ⟨57, true, (69071/500000)⟩, ⟨237, true, (185233/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨146, false, (69557/125000)⟩, ⟨346, true, (236311/1000000)⟩, ⟨246, true, (91543/500000)⟩, ⟨679, true, (137601/1000000)⟩, ⟨79, true, (35477/200000)⟩, ⟨179, true, (71571/500000)⟩, ⟨57, true, (69071/500000)⟩, ⟨237, true, (185233/1000000)⟩, ⟨236, true, (60459/500000)⟩, ⟨56, true, (32361/250000)⟩, ⟨156, true, (195053/1000000)⟩, ⟨678, true, (25003/200000)⟩, ⟨468, true, (10753/50000)⟩, ⟨367, true, (36847/250000)⟩, ⟨169, true, (8761/62500)⟩, ⟨15, true, (16327/125000)⟩, ⟨146, true, (12439/40000)⟩, ⟨129, true, (160167/500000)⟩, ⟨14, true, (69389/200000)⟩, ⟨157, true, (147813/1000000)⟩, ⟨137, true, (156817/1000000)⟩, ⟨279, true, (19967/125000)⟩, ⟨256, true, (130391/1000000)⟩, ⟨358, true, (101829/1000000)⟩, ⟨149, true, (132251/1000000)⟩, ⟨359, true, (299009/1000000)⟩, ⟨123, true, (75821/250000)⟩, ⟨124, true, (176407/250000)⟩, ⟨347, true, (32367/250000)⟩, ⟨579, true, (113009/1000000)⟩, ⟨37, false, (631727/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (109173/125000)⟩, ⟨349, false, (38174251249/50000000000)⟩, ⟨134, false, (86447/100000)⟩, ⟨129, false, (280977853/500000000)⟩, ⟨125, false, (82182662611/100000000000)⟩, ⟨249, false, (1645214087/2000000000)⟩, ⟨124, false, (86447/100000)⟩, ⟨245, false, (2488135671/4000000000)⟩, ⟨235, false, (708021/1000000)⟩, ⟨58, false, (434953/500000)⟩, ⟨48, false, (91797/125000)⟩, ⟨45, false, (5102922321/8000000000)⟩, ⟨35, false, (109173/125000)⟩, ⟨29, false, (2677584643/5000000000)⟩, ⟨27, false, (533981168641/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13553/100000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4409/8000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (17228844607/31250000000)⟩, ⟨345, true, (15827/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 17, 19, 20, 21, 23, 27, 28, 29, 30, 35, 36, 43, 46, 53, 57, 59, 61, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [35, 14, 63, 64, 65, 19, 29], ⟨567, true, (52691/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [35, 52, 21, 29, 26, 53, 49], ⟨579, true, (57581/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [35, 51, 58, 30, 28, 29, 19], ⟨127, true, (22199/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [36, 52, 59, 31, 11, 5, 66], ⟨267, true, (53687/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [37, 53, 60, 32, 61, 20, 18], ⟨167, true, (127551/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [5, 0, 55, 56, 32, 7], ⟨247, true, (148529/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [6, 1, 56, 57, 67, 7], ⟨347, true, (32909/250000)⟩⟩, ⟨.polynomial 51, [75, 6], ⟨35, true, (44077/62500)⟩⟩]
def state18 : List Endpoint := [⟨35, true, (44077/62500)⟩, ⟨347, true, (32909/250000)⟩, ⟨247, true, (148529/1000000)⟩, ⟨167, true, (127551/1000000)⟩, ⟨267, true, (53687/500000)⟩, ⟨127, true, (22199/62500)⟩, ⟨579, true, (57581/500000)⟩, ⟨567, true, (52691/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 52, [76, 7], ⟨58, true, (44077/62500)⟩⟩, ⟨.polynomial 53, [5, 59], ⟨124, true, (88403/125000)⟩⟩, ⟨.polynomial 54, [83, 19, 32], ⟨25, true, (70567/200000)⟩⟩, ⟨.polynomial 56, [83, 79, 24], ⟨37, true, (83347/250000)⟩⟩, ⟨.polynomial 57, [82, 18, 66], ⟨45, true, (162071/500000)⟩⟩, ⟨.polynomial 59, [84, 80, 25], ⟨48, true, (20053/50000)⟩⟩, ⟨.polynomial 60, [84, 18, 63], ⟨49, true, (72677/200000)⟩⟩, ⟨.polynomial 62, [22, 80, 73], ⟨235, true, (371233/1000000)⟩⟩]
def state19 : List Endpoint := [⟨235, true, (371233/1000000)⟩, ⟨49, true, (72677/200000)⟩, ⟨48, true, (20053/50000)⟩, ⟨45, true, (162071/500000)⟩, ⟨37, true, (83347/250000)⟩, ⟨25, true, (70567/200000)⟩, ⟨124, true, (88403/125000)⟩, ⟨58, true, (44077/62500)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 63, [24, 80, 73], ⟨123, true, (153459/500000)⟩⟩, ⟨.polynomial 72, [11, 38, 66], ⟨249, true, (80253/200000)⟩⟩, ⟨.polynomial 64, [40, 82, 28], ⟨125, true, (104611/250000)⟩⟩, ⟨.polynomial 65, [83, 82, 33], ⟨129, true, (10193/31250)⟩⟩, ⟨.polynomial 66, [13, 76, 69], ⟨349, true, (79409/250000)⟩⟩, ⟨.polynomial 67, [79, 77, 19], ⟨359, true, (150581/500000)⟩⟩, ⟨.polynomial 68, [73, 72, 17], ⟨146, true, (313551/1000000)⟩⟩, ⟨.polynomial 69, [73, 72, 26], ⟨469, true, (323601/1000000)⟩⟩]
def state20 : List Endpoint := [⟨469, true, (323601/1000000)⟩, ⟨146, true, (313551/1000000)⟩, ⟨359, true, (150581/500000)⟩, ⟨349, true, (79409/250000)⟩, ⟨129, true, (10193/31250)⟩, ⟨125, true, (104611/250000)⟩, ⟨249, true, (80253/200000)⟩, ⟨123, true, (153459/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 73, [23, 71, 35], ⟨568, true, (323397/1000000)⟩⟩, ⟨.polynomial 1, [12, 92, 96, 16, 67], ⟨56, true, (130357/1000000)⟩⟩, ⟨.polynomial 2, [16, 89, 8, 90, 61], ⟨246, true, (183447/1000000)⟩⟩, ⟨.polynomial 3, [102, 50, 19, 93, 67], ⟨38, true, (106009/1000000)⟩⟩, ⟨.polynomial 6, [18, 78, 1, 79, 28], ⟨247, true, (148857/1000000)⟩⟩, ⟨.polynomial 7, [18, 87, 21, 94, 69], ⟨57, true, (138979/1000000)⟩⟩, ⟨.polynomial 8, [22, 78, 45, 8, 62], ⟨59, true, (60067/500000)⟩⟩, ⟨.polynomial 74, [14, 55, 11, 92, 69], ⟨139, true, (10199/40000)⟩⟩]
def state21 : List Endpoint := [⟨139, true, (10199/40000)⟩, ⟨59, true, (60067/500000)⟩, ⟨57, true, (138979/1000000)⟩, ⟨247, true, (148857/1000000)⟩, ⟨38, true, (106009/1000000)⟩, ⟨246, true, (183447/1000000)⟩, ⟨56, true, (130357/1000000)⟩, ⟨568, true, (323397/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 12, [22, 80, 12, 87, 68], ⟨149, true, (133821/1000000)⟩⟩, ⟨.polynomial 13, [5, 86, 24, 93, 75], ⟨358, true, (51367/500000)⟩⟩, ⟨.polynomial 75, [33, 20, 81, 105, 9, 104, 77], ⟨678, true, (126969/1000000)⟩⟩, ⟨.polynomial 18, [53, 100, 86, 24, 105, 16, 74], ⟨17, true, (33437/200000)⟩⟩, ⟨.polynomial 19, [13, 101, 86, 17, 87, 58, 75], ⟨167, true, (64467/500000)⟩⟩, ⟨.polynomial 70, [108, 17, 13, 111, 22, 101, 75], ⟨69, true, (27249/250000)⟩⟩, ⟨.polynomial 21, [97, 101, 86, 46, 16, 102, 69], ⟨256, true, (131171/1000000)⟩⟩, ⟨.polynomial 76, [87, 46, 7, 104, 17, 36, 71], ⟨279, true, (169349/1000000)⟩⟩]
def state22 : List Endpoint := [⟨279, true, (169349/1000000)⟩, ⟨256, true, (131171/1000000)⟩, ⟨69, true, (27249/250000)⟩, ⟨167, true, (64467/500000)⟩, ⟨17, true, (33437/200000)⟩, ⟨678, true, (126969/1000000)⟩, ⟨358, true, (51367/500000)⟩, ⟨149, true, (133821/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨279, true, (169349/1000000)⟩, ⟨256, true, (131171/1000000)⟩, ⟨69, true, (27249/250000)⟩, ⟨167, true, (64467/500000)⟩, ⟨17, true, (33437/200000)⟩, ⟨678, true, (126969/1000000)⟩, ⟨358, true, (51367/500000)⟩, ⟨149, true, (133821/1000000)⟩, ⟨139, true, (10199/40000)⟩, ⟨59, true, (60067/500000)⟩, ⟨57, true, (138979/1000000)⟩, ⟨247, true, (148857/1000000)⟩, ⟨56, true, (130357/1000000)⟩, ⟨469, true, (323601/1000000)⟩, ⟨359, true, (150581/500000)⟩, ⟨349, true, (79409/250000)⟩, ⟨129, true, (10193/31250)⟩, ⟨123, true, (153459/500000)⟩, ⟨235, true, (371233/1000000)⟩, ⟨49, true, (72677/200000)⟩, ⟨48, true, (20053/50000)⟩, ⟨37, true, (83347/250000)⟩, ⟨124, true, (88403/125000)⟩, ⟨58, true, (44077/62500)⟩, ⟨35, true, (44077/62500)⟩, ⟨347, true, (32909/250000)⟩, ⟨267, true, (53687/500000)⟩, ⟨579, true, (57581/500000)⟩, ⟨179, true, (71571/500000)⟩, ⟨237, true, (185233/1000000)⟩, ⟨37, false, (631727/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (109173/125000)⟩, ⟨349, false, (38174251249/50000000000)⟩, ⟨134, false, (86447/100000)⟩, ⟨129, false, (280977853/500000000)⟩, ⟨125, false, (82182662611/100000000000)⟩, ⟨249, false, (1645214087/2000000000)⟩, ⟨124, false, (86447/100000)⟩, ⟨245, false, (2488135671/4000000000)⟩, ⟨235, false, (708021/1000000)⟩, ⟨58, false, (434953/500000)⟩, ⟨48, false, (91797/125000)⟩, ⟨45, false, (5102922321/8000000000)⟩, ⟨35, false, (109173/125000)⟩, ⟨29, false, (2677584643/5000000000)⟩, ⟨27, false, (533981168641/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13553/100000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4409/8000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (17228844607/31250000000)⟩, ⟨345, true, (15827/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16, 18, 19, 20, 23, 24, 25, 26, 28, 30, 31, 32, 33, 36, 38, 45, 47, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 26, [22, 56, 7, 29, 16, 25, 37], ⟨137, true, (40571/250000)⟩⟩, ⟨.polynomial 27, [23, 28, 8, 66, 17, 55, 38], ⟨157, true, (151013/1000000)⟩⟩, ⟨.polynomial 71, [75, 4, 65], ⟨29, true, (73749/250000)⟩⟩, ⟨.polynomial 35, [73, 13, 57], ⟨45, true, (324979/1000000)⟩⟩, ⟨.polynomial 36, [74, 8, 55], ⟨14, true, (70637/200000)⟩⟩, ⟨.polynomial 39, [73, 72, 10], ⟨78, true, (312969/1000000)⟩⟩, ⟨.polynomial 42, [17, 6, 55], ⟨249, true, (205603/500000)⟩⟩, ⟨.polynomial 46, [58, 57, 10], ⟨146, true, (157467/500000)⟩⟩]
def state23 : List Endpoint := [⟨146, true, (157467/500000)⟩, ⟨249, true, (205603/500000)⟩, ⟨78, true, (312969/1000000)⟩, ⟨14, true, (70637/200000)⟩, ⟨45, true, (324979/1000000)⟩, ⟨29, true, (73749/250000)⟩, ⟨157, true, (151013/1000000)⟩, ⟨137, true, (40571/250000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 47, [3, 51], ⟨15, true, (26593/200000)⟩⟩, ⟨.polynomial 48, [27, 48], ⟨234, true, (29101/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [56, 36, 78, 83, 79, 26, 38], ⟨169, true, (142343/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [56, 74, 13, 84, 35, 29, 25], ⟨356, true, (96399/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [57, 75, 14, 85, 33, 41, 68], ⟨367, true, (153519/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [57, 1, 25, 85, 33, 73, 66], ⟨468, true, (229007/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [58, 2, 26, 86, 37, 20], ⟨568, true, (326691/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [45, 2, 83, 87, 6, 74, 13], ⟨156, true, (197181/1000000)⟩⟩]
def state24 : List Endpoint := [⟨156, true, (197181/1000000)⟩, ⟨568, true, (326691/1000000)⟩, ⟨468, true, (229007/1000000)⟩, ⟨367, true, (153519/1000000)⟩, ⟨356, true, (96399/250000)⟩, ⟨169, true, (142343/1000000)⟩, ⟨234, true, (29101/200000)⟩, ⟨15, true, (26593/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [46, 3, 84, 88, 25, 30, 43], ⟨569, true, (17969/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [59, 3, 84, 88, 13, 40], ⟨56, true, (130463/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [60, 4, 85, 89, 62, 80, 24], ⟨356, false, (623133/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [60, 4, 86, 1, 94, 37, 85], ⟨236, true, (24549/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [61, 67, 14, 30, 95, 38, 86], ⟨237, true, (1931/10000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [61, 79, 86, 0, 37, 29, 69], ⟨179, true, (144903/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [61, 76, 87, 33, 19, 41, 31], ⟨79, true, (36529/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [62, 77, 88, 34, 86, 36, 6], ⟨679, true, (69811/500000)⟩⟩]
def state25 : List Endpoint := [⟨679, true, (69811/500000)⟩, ⟨79, true, (36529/200000)⟩, ⟨179, true, (144903/1000000)⟩, ⟨237, true, (1931/10000)⟩, ⟨236, true, (24549/200000)⟩, ⟨356, false, (623133/1000000)⟩, ⟨56, true, (130463/1000000)⟩, ⟨569, true, (17969/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [59, 13, 87, 88, 46, 17], ⟨246, true, (46273/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [60, 14, 88, 89, 15, 86, 40], ⟨346, true, (241151/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [61, 15, 89, 90, 64, 33], ⟨146, false, (139049/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [62, 16, 90, 91, 92, 25, 54], ⟨567, true, (26567/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [62, 79, 27, 53, 42, 80, 76], ⟨579, true, (57697/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [62, 78, 85, 54, 46, 51, 45], ⟨127, true, (358999/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [63, 79, 86, 55, 10, 5, 93], ⟨267, true, (337/3125)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [12, 3, 18, 89, 55, 13], ⟨57, true, (6987/50000)⟩⟩]
def state26 : List Endpoint := [⟨57, true, (6987/50000)⟩, ⟨267, true, (337/3125)⟩, ⟨127, true, (358999/1000000)⟩, ⟨579, true, (57697/500000)⟩, ⟨567, true, (26567/250000)⟩, ⟨146, false, (139049/250000)⟩, ⟨346, true, (241151/1000000)⟩, ⟨246, true, (46273/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨57, true, (6987/50000)⟩, ⟨267, true, (337/3125)⟩, ⟨127, true, (358999/1000000)⟩, ⟨579, true, (57697/500000)⟩, ⟨567, true, (26567/250000)⟩, ⟨146, false, (139049/250000)⟩, ⟨346, true, (241151/1000000)⟩, ⟨246, true, (46273/250000)⟩, ⟨679, true, (69811/500000)⟩, ⟨79, true, (36529/200000)⟩, ⟨179, true, (144903/1000000)⟩, ⟨237, true, (1931/10000)⟩, ⟨236, true, (24549/200000)⟩, ⟨356, false, (623133/1000000)⟩, ⟨56, true, (130463/1000000)⟩, ⟨156, true, (197181/1000000)⟩, ⟨468, true, (229007/1000000)⟩, ⟨367, true, (153519/1000000)⟩, ⟨356, true, (96399/250000)⟩, ⟨169, true, (142343/1000000)⟩, ⟨15, true, (26593/200000)⟩, ⟨146, true, (157467/500000)⟩, ⟨14, true, (70637/200000)⟩, ⟨279, true, (169349/1000000)⟩, ⟨256, true, (131171/1000000)⟩, ⟨167, true, (64467/500000)⟩, ⟨358, true, (51367/500000)⟩, ⟨149, true, (133821/1000000)⟩, ⟨124, true, (88403/125000)⟩, ⟨37, false, (631727/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (109173/125000)⟩, ⟨349, false, (38174251249/50000000000)⟩, ⟨134, false, (86447/100000)⟩, ⟨129, false, (280977853/500000000)⟩, ⟨125, false, (82182662611/100000000000)⟩, ⟨249, false, (1645214087/2000000000)⟩, ⟨124, false, (86447/100000)⟩, ⟨245, false, (2488135671/4000000000)⟩, ⟨235, false, (708021/1000000)⟩, ⟨58, false, (434953/500000)⟩, ⟨48, false, (91797/125000)⟩, ⟨45, false, (5102922321/8000000000)⟩, ⟨35, false, (109173/125000)⟩, ⟨29, false, (2677584643/5000000000)⟩, ⟨27, false, (533981168641/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13553/100000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4409/8000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (17228844607/31250000000)⟩, ⟨345, true, (15827/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 23, 24, 27, 32, 33, 35, 38, 39, 54, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [5, 25, 49, 50, 28, 7], ⟨247, true, (149201/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [6, 26, 50, 51, 61, 7], ⟨347, true, (132507/1000000)⟩⟩, ⟨.polynomial 51, [69, 6], ⟨35, true, (353059/500000)⟩⟩, ⟨.polynomial 52, [70, 7], ⟨58, true, (353059/500000)⟩⟩, ⟨.polynomial 53, [5, 53], ⟨124, true, (70769/100000)⟩⟩, ⟨.polynomial 54, [77, 19, 29], ⟨25, true, (177317/500000)⟩⟩, ⟨.polynomial 56, [77, 73, 23], ⟨37, true, (339519/1000000)⟩⟩, ⟨.polynomial 57, [76, 7, 60], ⟨45, true, (16287/50000)⟩⟩]
def state27 : List Endpoint := [⟨45, true, (16287/50000)⟩, ⟨37, true, (339519/1000000)⟩, ⟨25, true, (177317/500000)⟩, ⟨124, true, (70769/100000)⟩, ⟨58, true, (353059/500000)⟩, ⟨35, true, (353059/500000)⟩, ⟨347, true, (132507/1000000)⟩, ⟨247, true, (149201/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 59, [78, 74, 24], ⟨48, true, (415007/1000000)⟩⟩, ⟨.polynomial 60, [78, 18, 57], ⟨49, true, (73729/200000)⟩⟩, ⟨.polynomial 62, [21, 74, 67], ⟨235, true, (3791/10000)⟩⟩, ⟨.polynomial 63, [23, 74, 67], ⟨123, true, (61749/200000)⟩⟩, ⟨.polynomial 72, [11, 35, 60], ⟨249, true, (8231/20000)⟩⟩, ⟨.polynomial 64, [37, 76, 28], ⟨125, true, (52669/125000)⟩⟩, ⟨.polynomial 65, [77, 76, 33], ⟨129, true, (328343/1000000)⟩⟩, ⟨.polynomial 66, [13, 70, 63], ⟨349, true, (318507/1000000)⟩⟩]
def state28 : List Endpoint := [⟨349, true, (318507/1000000)⟩, ⟨129, true, (328343/1000000)⟩, ⟨125, true, (52669/125000)⟩, ⟨249, true, (8231/20000)⟩, ⟨123, true, (61749/200000)⟩, ⟨235, true, (3791/10000)⟩, ⟨49, true, (73729/200000)⟩, ⟨48, true, (415007/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 67, [73, 71, 19], ⟨359, true, (150697/500000)⟩⟩, ⟨.polynomial 69, [66, 65, 25], ⟨469, true, (162811/500000)⟩⟩, ⟨.polynomial 1, [10, 84, 88, 14, 59], ⟨56, true, (8167/62500)⟩⟩, ⟨.polynomial 2, [14, 81, 6, 82, 53], ⟨246, true, (92613/500000)⟩⟩, ⟨.polynomial 3, [94, 46, 17, 85, 59], ⟨38, true, (26561/250000)⟩⟩, ⟨.polynomial 6, [16, 70, 1, 71, 26], ⟨247, true, (74651/500000)⟩⟩, ⟨.polynomial 8, [19, 69, 42, 5, 53], ⟨59, true, (121073/1000000)⟩⟩, ⟨.polynomial 77, [20, 27, 4, 80, 36], ⟨57, true, (69961/500000)⟩⟩]
def state29 : List Endpoint := [⟨57, true, (69961/500000)⟩, ⟨59, true, (121073/1000000)⟩, ⟨247, true, (74651/500000)⟩, ⟨38, true, (26561/250000)⟩, ⟨246, true, (92613/500000)⟩, ⟨56, true, (8167/62500)⟩, ⟨469, true, (162811/500000)⟩, ⟨359, true, (150697/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 78, [5, 50, 20, 42, 67], ⟨568, true, (327119/1000000)⟩⟩, ⟨.polynomial 74, [13, 52, 10, 85, 62], ⟨139, true, (257197/1000000)⟩⟩, ⟨.polynomial 12, [21, 73, 11, 80, 61], ⟨149, true, (16779/125000)⟩⟩, ⟨.polynomial 13, [6, 79, 23, 86, 68], ⟨358, true, (25719/250000)⟩⟩, ⟨.polynomial 75, [32, 19, 74, 98, 3, 97, 70], ⟨678, true, (16299/125000)⟩⟩, ⟨.polynomial 18, [51, 93, 79, 23, 98, 15, 67], ⟨17, true, (168821/1000000)⟩⟩, ⟨.polynomial 19, [51, 94, 79, 16, 80, 54, 68], ⟨167, true, (129693/1000000)⟩⟩, ⟨.polynomial 70, [101, 16, 13, 104, 21, 94, 68], ⟨69, true, (27503/250000)⟩⟩]
def state30 : List Endpoint := [⟨69, true, (27503/250000)⟩, ⟨167, true, (129693/1000000)⟩, ⟨17, true, (168821/1000000)⟩, ⟨678, true, (16299/125000)⟩, ⟨358, true, (25719/250000)⟩, ⟨149, true, (16779/125000)⟩, ⟨139, true, (257197/1000000)⟩, ⟨568, true, (327119/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 21, [90, 94, 79, 44, 15, 95, 62], ⟨256, true, (16431/125000)⟩⟩, ⟨.polynomial 76, [80, 44, 7, 97, 16, 35, 64], ⟨279, true, (85917/500000)⟩⟩, ⟨.polynomial 26, [29, 89, 7, 45, 19, 32, 70], ⟨137, true, (164407/1000000)⟩⟩, ⟨.polynomial 27, [30, 38, 8, 99, 20, 88, 71], ⟨157, true, (15157/100000)⟩⟩, ⟨.polynomial 71, [108, 4, 98], ⟨29, true, (74003/250000)⟩⟩, ⟨.polynomial 35, [106, 13, 90], ⟨45, true, (162961/500000)⟩⟩, ⟨.polynomial 36, [107, 8, 88], ⟨14, true, (354821/1000000)⟩⟩, ⟨.polynomial 39, [106, 105, 10], ⟨78, true, (39549/125000)⟩⟩]
def state31 : List Endpoint := [⟨78, true, (39549/125000)⟩, ⟨14, true, (354821/1000000)⟩, ⟨45, true, (162961/500000)⟩, ⟨29, true, (74003/250000)⟩, ⟨157, true, (15157/100000)⟩, ⟨137, true, (164407/1000000)⟩, ⟨279, true, (85917/500000)⟩, ⟨256, true, (16431/125000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨78, true, (39549/125000)⟩, ⟨14, true, (354821/1000000)⟩, ⟨45, true, (162961/500000)⟩, ⟨29, true, (74003/250000)⟩, ⟨157, true, (15157/100000)⟩, ⟨137, true, (164407/1000000)⟩, ⟨279, true, (85917/500000)⟩, ⟨256, true, (16431/125000)⟩, ⟨69, true, (27503/250000)⟩, ⟨167, true, (129693/1000000)⟩, ⟨678, true, (16299/125000)⟩, ⟨358, true, (25719/250000)⟩, ⟨149, true, (16779/125000)⟩, ⟨139, true, (257197/1000000)⟩, ⟨57, true, (69961/500000)⟩, ⟨59, true, (121073/1000000)⟩, ⟨247, true, (74651/500000)⟩, ⟨56, true, (8167/62500)⟩, ⟨469, true, (162811/500000)⟩, ⟨359, true, (150697/500000)⟩, ⟨349, true, (318507/1000000)⟩, ⟨129, true, (328343/1000000)⟩, ⟨123, true, (61749/200000)⟩, ⟨235, true, (3791/10000)⟩, ⟨49, true, (73729/200000)⟩, ⟨48, true, (415007/1000000)⟩, ⟨37, true, (339519/1000000)⟩, ⟨124, true, (70769/100000)⟩, ⟨58, true, (353059/500000)⟩, ⟨35, true, (353059/500000)⟩, ⟨347, true, (132507/1000000)⟩, ⟨267, true, (337/3125)⟩, ⟨579, true, (57697/500000)⟩, ⟨567, true, (26567/250000)⟩, ⟨179, true, (144903/1000000)⟩, ⟨237, true, (1931/10000)⟩, ⟨37, false, (631727/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (109173/125000)⟩, ⟨349, false, (38174251249/50000000000)⟩, ⟨134, false, (86447/100000)⟩, ⟨129, false, (280977853/500000000)⟩, ⟨125, false, (82182662611/100000000000)⟩, ⟨249, false, (1645214087/2000000000)⟩, ⟨124, false, (86447/100000)⟩, ⟨245, false, (2488135671/4000000000)⟩, ⟨235, false, (708021/1000000)⟩, ⟨58, false, (434953/500000)⟩, ⟨48, false, (91797/125000)⟩, ⟨45, false, (5102922321/8000000000)⟩, ⟨35, false, (109173/125000)⟩, ⟨29, false, (2677584643/5000000000)⟩, ⟨27, false, (533981168641/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13553/100000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4409/8000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (17228844607/31250000000)⟩, ⟨345, true, (15827/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 21, 22, 23, 24, 25, 28, 29, 30, 31, 33, 35, 36, 37, 38, 41, 43, 44, 50, 51, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 42, [16, 6, 55], ⟨249, true, (51767/125000)⟩⟩, ⟨.polynomial 46, [58, 57, 10], ⟨146, true, (315693/1000000)⟩⟩, ⟨.polynomial 79, [35, 55, 12], ⟨568, true, (16483/50000)⟩⟩, ⟨.polynomial 47, [4, 52], ⟨15, true, (133581/1000000)⟩⟩, ⟨.polynomial 48, [27, 49], ⟨234, true, (37147/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [57, 36, 79, 84, 80, 26, 39], ⟨169, true, (143027/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [57, 75, 14, 85, 35, 29, 25], ⟨356, true, (387643/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [58, 76, 15, 86, 33, 42, 69], ⟨367, true, (1251/8000)⟩⟩]
def state32 : List Endpoint := [⟨367, true, (1251/8000)⟩, ⟨356, true, (387643/1000000)⟩, ⟨169, true, (143027/1000000)⟩, ⟨234, true, (37147/250000)⟩, ⟨15, true, (133581/1000000)⟩, ⟨568, true, (16483/50000)⟩, ⟨146, true, (315693/1000000)⟩, ⟨249, true, (51767/125000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [58, 1, 25, 86, 33, 74, 67], ⟨468, true, (235919/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [45, 1, 83, 87, 5, 74, 13], ⟨156, true, (98849/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [46, 2, 84, 88, 25, 29, 42], ⟨569, true, (144181/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [59, 2, 84, 88, 13, 39], ⟨56, true, (26139/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [60, 3, 85, 89, 62, 80, 23], ⟨356, false, (124623/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [60, 10, 86, 1, 94, 36, 85], ⟨236, true, (61793/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [61, 67, 14, 28, 95, 37, 86], ⟨237, true, (3079/15625)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [61, 79, 86, 0, 36, 28, 69], ⟨179, true, (3637/25000)⟩⟩]
def state33 : List Endpoint := [⟨179, true, (3637/25000)⟩, ⟨237, true, (3079/15625)⟩, ⟨236, true, (61793/500000)⟩, ⟨356, false, (124623/200000)⟩, ⟨56, true, (26139/200000)⟩, ⟨569, true, (144181/1000000)⟩, ⟨156, true, (98849/500000)⟩, ⟨468, true, (235919/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [61, 76, 87, 32, 19, 40, 31], ⟨79, true, (92121/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [62, 77, 88, 33, 86, 35, 6], ⟨679, true, (140063/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [59, 12, 87, 88, 45, 17], ⟨246, true, (92827/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [60, 13, 88, 89, 14, 86, 39], ⟨346, true, (121679/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [61, 14, 89, 90, 64, 32], ⟨146, false, (17379/31250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [62, 15, 90, 91, 92, 25, 53], ⟨567, true, (106399/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [62, 79, 27, 52, 41, 80, 76], ⟨579, true, (115419/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [62, 78, 85, 53, 45, 50, 44], ⟨127, true, (360741/1000000)⟩⟩]
def state34 : List Endpoint := [⟨127, true, (360741/1000000)⟩, ⟨579, true, (115419/1000000)⟩, ⟨567, true, (106399/1000000)⟩, ⟨146, false, (17379/31250)⟩, ⟨346, true, (121679/500000)⟩, ⟨246, true, (92827/500000)⟩, ⟨679, true, (140063/1000000)⟩, ⟨79, true, (92121/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [63, 79, 86, 54, 10, 5, 93], ⟨267, true, (108011/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [12, 3, 17, 89, 54, 13], ⟨57, true, (70039/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [5, 35, 82, 83, 53, 7], ⟨247, true, (149391/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [6, 36, 83, 84, 94, 7], ⟨347, true, (33223/250000)⟩⟩, ⟨.polynomial 51, [102, 6], ⟨35, true, (706249/1000000)⟩⟩, ⟨.polynomial 52, [103, 7], ⟨58, true, (706249/1000000)⟩⟩, ⟨.polynomial 53, [5, 86], ⟨124, true, (707861/1000000)⟩⟩, ⟨.polynomial 54, [110, 19, 38], ⟨25, true, (355143/1000000)⟩⟩]
def state35 : List Endpoint := [⟨25, true, (355143/1000000)⟩, ⟨124, true, (707861/1000000)⟩, ⟨58, true, (706249/1000000)⟩, ⟨35, true, (706249/1000000)⟩, ⟨347, true, (33223/250000)⟩, ⟨247, true, (149391/1000000)⟩, ⟨57, true, (70039/500000)⟩, ⟨267, true, (108011/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨25, true, (355143/1000000)⟩, ⟨124, true, (707861/1000000)⟩, ⟨58, true, (706249/1000000)⟩, ⟨35, true, (706249/1000000)⟩, ⟨347, true, (33223/250000)⟩, ⟨247, true, (149391/1000000)⟩, ⟨57, true, (70039/500000)⟩, ⟨267, true, (108011/1000000)⟩, ⟨127, true, (360741/1000000)⟩, ⟨579, true, (115419/1000000)⟩, ⟨567, true, (106399/1000000)⟩, ⟨146, false, (17379/31250)⟩, ⟨679, true, (140063/1000000)⟩, ⟨79, true, (92121/500000)⟩, ⟨179, true, (3637/25000)⟩, ⟨237, true, (3079/15625)⟩, ⟨236, true, (61793/500000)⟩, ⟨356, false, (124623/200000)⟩, ⟨156, true, (98849/500000)⟩, ⟨468, true, (235919/1000000)⟩, ⟨367, true, (1251/8000)⟩, ⟨169, true, (143027/1000000)⟩, ⟨15, true, (133581/1000000)⟩, ⟨146, true, (315693/1000000)⟩, ⟨14, true, (354821/1000000)⟩, ⟨279, true, (85917/500000)⟩, ⟨256, true, (16431/125000)⟩, ⟨678, true, (16299/125000)⟩, ⟨358, true, (25719/250000)⟩, ⟨149, true, (16779/125000)⟩, ⟨37, false, (631727/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (109173/125000)⟩, ⟨349, false, (38174251249/50000000000)⟩, ⟨134, false, (86447/100000)⟩, ⟨129, false, (280977853/500000000)⟩, ⟨125, false, (82182662611/100000000000)⟩, ⟨249, false, (1645214087/2000000000)⟩, ⟨124, false, (86447/100000)⟩, ⟨245, false, (2488135671/4000000000)⟩, ⟨235, false, (708021/1000000)⟩, ⟨58, false, (434953/500000)⟩, ⟨48, false, (91797/125000)⟩, ⟨45, false, (5102922321/8000000000)⟩, ⟨35, false, (109173/125000)⟩, ⟨29, false, (2677584643/5000000000)⟩, ⟨27, false, (533981168641/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13553/100000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4409/8000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (17228844607/31250000000)⟩, ⟨345, true, (15827/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 22, 23, 24, 26, 28, 30, 33, 38, 39, 42, 43, 44, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 56, [72, 68, 20], ⟨37, true, (2739/8000)⟩⟩, ⟨.polynomial 57, [71, 7, 55], ⟨45, true, (163039/500000)⟩⟩, ⟨.polynomial 59, [73, 69, 21], ⟨48, true, (421919/1000000)⟩⟩, ⟨.polynomial 60, [73, 16, 52], ⟨49, true, (185121/500000)⟩⟩, ⟨.polynomial 62, [19, 69, 62], ⟨235, true, (23941/62500)⟩⟩, ⟨.polynomial 63, [21, 69, 62], ⟨123, true, (154793/500000)⟩⟩, ⟨.polynomial 72, [11, 31, 55], ⟨249, true, (16569/40000)⟩⟩, ⟨.polynomial 64, [33, 71, 25], ⟨125, true, (211073/500000)⟩⟩]
def state36 : List Endpoint := [⟨125, true, (211073/500000)⟩, ⟨249, true, (16569/40000)⟩, ⟨123, true, (154793/500000)⟩, ⟨235, true, (23941/62500)⟩, ⟨49, true, (185121/500000)⟩, ⟨48, true, (421919/1000000)⟩, ⟨45, true, (163039/500000)⟩, ⟨37, true, (2739/8000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 65, [72, 71, 29], ⟨129, true, (329027/1000000)⟩⟩, ⟨.polynomial 66, [13, 65, 58], ⟨349, true, (79723/250000)⟩⟩, ⟨.polynomial 67, [68, 66, 19], ⟨359, true, (301419/1000000)⟩⟩, ⟨.polynomial 69, [61, 60, 23], ⟨469, true, (326063/1000000)⟩⟩, ⟨.polynomial 73, [22, 59, 39], ⟨568, true, (329791/1000000)⟩⟩, ⟨.polynomial 1, [11, 80, 84, 15, 55], ⟨56, true, (130731/1000000)⟩⟩, ⟨.polynomial 2, [15, 77, 7, 78, 49], ⟨246, true, (185697/1000000)⟩⟩, ⟨.polynomial 3, [90, 43, 18, 81, 55], ⟨38, true, (2657/25000)⟩⟩]
def state37 : List Endpoint := [⟨38, true, (2657/25000)⟩, ⟨246, true, (185697/1000000)⟩, ⟨56, true, (130731/1000000)⟩, ⟨568, true, (329791/1000000)⟩, ⟨469, true, (326063/1000000)⟩, ⟨359, true, (301419/1000000)⟩, ⟨349, true, (79723/250000)⟩, ⟨129, true, (329027/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 6, [17, 66, 1, 67, 27], ⟨247, true, (149427/1000000)⟩⟩, ⟨.polynomial 8, [20, 65, 39, 6, 49], ⟨59, true, (15163/125000)⟩⟩, ⟨.polynomial 77, [21, 28, 4, 76, 35], ⟨57, true, (70053/500000)⟩⟩, ⟨.polynomial 74, [13, 48, 10, 80, 57], ⟨139, true, (257911/1000000)⟩⟩, ⟨.polynomial 12, [21, 68, 11, 75, 56], ⟨149, true, (33591/250000)⟩⟩, ⟨.polynomial 13, [5, 74, 23, 81, 63], ⟨358, true, (102897/1000000)⟩⟩, ⟨.polynomial 75, [32, 19, 69, 93, 9, 92, 65], ⟨678, true, (6601/50000)⟩⟩, ⟨.polynomial 18, [47, 88, 74, 23, 93, 15, 62], ⟨17, true, (169261/1000000)⟩⟩]
def state38 : List Endpoint := [⟨17, true, (169261/1000000)⟩, ⟨678, true, (6601/50000)⟩, ⟨358, true, (102897/1000000)⟩, ⟨149, true, (33591/250000)⟩, ⟨139, true, (257911/1000000)⟩, ⟨57, true, (70053/500000)⟩, ⟨59, true, (15163/125000)⟩, ⟨247, true, (149427/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 19, [47, 89, 74, 16, 75, 50, 63], ⟨167, true, (64983/500000)⟩⟩, ⟨.polynomial 70, [96, 16, 13, 99, 21, 89, 63], ⟨69, true, (22061/200000)⟩⟩, ⟨.polynomial 21, [85, 89, 74, 42, 15, 90, 57], ⟨256, true, (26313/200000)⟩⟩, ⟨.polynomial 76, [75, 42, 7, 92, 16, 35, 59], ⟨279, true, (172943/1000000)⟩⟩, ⟨.polynomial 26, [29, 84, 7, 43, 19, 32, 65], ⟨137, true, (20671/125000)⟩⟩, ⟨.polynomial 27, [30, 38, 8, 94, 20, 83, 66], ⟨157, true, (151707/1000000)⟩⟩, ⟨.polynomial 71, [103, 4, 93], ⟨29, true, (59261/200000)⟩⟩, ⟨.polynomial 35, [101, 12, 85], ⟨45, true, (163053/500000)⟩⟩]
def state39 : List Endpoint := [⟨45, true, (163053/500000)⟩, ⟨29, true, (59261/200000)⟩, ⟨157, true, (151707/1000000)⟩, ⟨137, true, (20671/125000)⟩, ⟨279, true, (172943/1000000)⟩, ⟨256, true, (26313/200000)⟩, ⟨69, true, (22061/200000)⟩, ⟨167, true, (64983/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 36, [102, 8, 83], ⟨14, true, (355261/1000000)⟩⟩, ⟨.polynomial 39, [101, 100, 10], ⟨78, true, (15901/50000)⟩⟩, ⟨.polynomial 42, [17, 6, 83], ⟨249, true, (41537/100000)⟩⟩, ⟨.polynomial 46, [86, 85, 10], ⟨146, true, (157983/500000)⟩⟩, ⟨.polynomial 79, [46, 83, 13], ⟨568, true, (331419/1000000)⟩⟩, ⟨.polynomial 47, [4, 80], ⟨15, true, (133747/1000000)⟩⟩, ⟨.polynomial 48, [33, 77], ⟨234, true, (150139/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [85, 46, 107, 112, 108, 30, 53], ⟨169, true, (143247/1000000)⟩⟩]
def state40 : List Endpoint := [⟨169, true, (143247/1000000)⟩, ⟨234, true, (150139/1000000)⟩, ⟨15, true, (133747/1000000)⟩, ⟨568, true, (331419/1000000)⟩, ⟨146, true, (157983/500000)⟩, ⟨249, true, (41537/100000)⟩, ⟨78, true, (15901/50000)⟩, ⟨14, true, (355261/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [85, 103, 14, 113, 43, 35, 29], ⟨356, true, (194269/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [86, 104, 15, 114, 40, 56, 97], ⟨367, true, (7887/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [86, 1, 28, 114, 39, 102, 95], ⟨468, true, (59831/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [73, 1, 111, 115, 5, 102, 13], ⟨156, true, (39567/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [74, 2, 112, 116, 26, 33, 53], ⟨569, true, (14427/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [87, 2, 112, 116, 13, 47], ⟨56, true, (26147/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [88, 3, 113, 117, 90, 108, 24], ⟨356, false, (77889/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [88, 10, 114, 1, 122, 42, 113], ⟨236, true, (124009/1000000)⟩⟩]
def state41 : List Endpoint := [⟨236, true, (124009/1000000)⟩, ⟨356, false, (77889/125000)⟩, ⟨56, true, (26147/200000)⟩, ⟨569, true, (14427/100000)⟩, ⟨156, true, (39567/200000)⟩, ⟨468, true, (59831/250000)⟩, ⟨367, true, (7887/50000)⟩, ⟨356, true, (194269/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨236, true, (124009/1000000)⟩, ⟨356, false, (77889/125000)⟩, ⟨56, true, (26147/200000)⟩, ⟨569, true, (14427/100000)⟩, ⟨156, true, (39567/200000)⟩, ⟨468, true, (59831/250000)⟩, ⟨367, true, (7887/50000)⟩, ⟨169, true, (143247/1000000)⟩, ⟨234, true, (150139/1000000)⟩, ⟨15, true, (133747/1000000)⟩, ⟨146, true, (157983/500000)⟩, ⟨249, true, (41537/100000)⟩, ⟨78, true, (15901/50000)⟩, ⟨14, true, (355261/1000000)⟩, ⟨29, true, (59261/200000)⟩, ⟨157, true, (151707/1000000)⟩, ⟨137, true, (20671/125000)⟩, ⟨279, true, (172943/1000000)⟩, ⟨256, true, (26313/200000)⟩, ⟨167, true, (64983/500000)⟩, ⟨678, true, (6601/50000)⟩, ⟨358, true, (102897/1000000)⟩, ⟨149, true, (33591/250000)⟩, ⟨139, true, (257911/1000000)⟩, ⟨57, true, (70053/500000)⟩, ⟨59, true, (15163/125000)⟩, ⟨247, true, (149427/1000000)⟩, ⟨469, true, (326063/1000000)⟩, ⟨359, true, (301419/1000000)⟩, ⟨349, true, (79723/250000)⟩, ⟨129, true, (329027/1000000)⟩, ⟨123, true, (154793/500000)⟩, ⟨235, true, (23941/62500)⟩, ⟨49, true, (185121/500000)⟩, ⟨124, true, (707861/1000000)⟩, ⟨35, true, (706249/1000000)⟩, ⟨347, true, (33223/250000)⟩, ⟨579, true, (115419/1000000)⟩, ⟨37, false, (631727/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (109173/125000)⟩, ⟨349, false, (38174251249/50000000000)⟩, ⟨134, false, (86447/100000)⟩, ⟨129, false, (280977853/500000000)⟩, ⟨125, false, (82182662611/100000000000)⟩, ⟨249, false, (1645214087/2000000000)⟩, ⟨124, false, (86447/100000)⟩, ⟨245, false, (2488135671/4000000000)⟩, ⟨235, false, (708021/1000000)⟩, ⟨58, false, (434953/500000)⟩, ⟨48, false, (91797/125000)⟩, ⟨45, false, (5102922321/8000000000)⟩, ⟨35, false, (109173/125000)⟩, ⟨29, false, (2677584643/5000000000)⟩, ⟨27, false, (533981168641/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13553/100000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4409/8000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (17228844607/31250000000)⟩, ⟨345, true, (15827/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 25, 26, 27, 28, 29, 30, 31, 36, 37, 38, 39, 42, 43, 44, 49, 51, 52, 57, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [49, 55, 12, 24, 83, 32, 74], ⟨237, true, (99519/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [49, 67, 74, 0, 31, 24, 57], ⟨179, true, (2276/15625)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [49, 64, 75, 28, 16, 35, 27], ⟨79, true, (92343/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [50, 65, 76, 29, 74, 30, 6], ⟨679, true, (140161/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [47, 11, 75, 76, 38, 15], ⟨246, true, (185887/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [48, 12, 76, 77, 13, 74, 34], ⟨346, true, (244459/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [49, 13, 77, 78, 52, 28], ⟨146, false, (278053/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [50, 14, 78, 79, 80, 22, 44], ⟨567, true, (4257/40000)⟩⟩]
def state42 : List Endpoint := [⟨567, true, (4257/40000)⟩, ⟨146, false, (278053/500000)⟩, ⟨346, true, (244459/1000000)⟩, ⟨246, true, (185887/1000000)⟩, ⟨679, true, (140161/1000000)⟩, ⟨79, true, (92343/500000)⟩, ⟨179, true, (2276/15625)⟩, ⟨237, true, (99519/500000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [50, 67, 24, 44, 36, 68, 64], ⟨579, true, (115421/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [50, 66, 73, 45, 40, 43, 39], ⟨127, true, (361483/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [51, 67, 74, 46, 10, 5, 81], ⟨267, true, (108091/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [12, 3, 17, 77, 46, 13], ⟨57, true, (17517/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [5, 31, 70, 71, 46, 7], ⟨247, true, (29893/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [6, 32, 71, 72, 82, 7], ⟨347, true, (66541/500000)⟩⟩, ⟨.polynomial 51, [90, 6], ⟨35, true, (28251/40000)⟩⟩, ⟨.polynomial 52, [91, 7], ⟨58, true, (28251/40000)⟩⟩]
def state43 : List Endpoint := [⟨58, true, (28251/40000)⟩, ⟨35, true, (28251/40000)⟩, ⟨347, true, (66541/500000)⟩, ⟨247, true, (29893/200000)⟩, ⟨57, true, (17517/125000)⟩, ⟨267, true, (108091/1000000)⟩, ⟨127, true, (361483/1000000)⟩, ⟨579, true, (115421/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 53, [5, 74], ⟨124, true, (707941/1000000)⟩⟩, ⟨.polynomial 54, [98, 19, 35], ⟨25, true, (3553/10000)⟩⟩, ⟨.polynomial 56, [98, 94, 24], ⟨37, true, (17187/50000)⟩⟩, ⟨.polynomial 57, [97, 7, 81], ⟨45, true, (40767/125000)⟩⟩, ⟨.polynomial 59, [99, 95, 25], ⟨48, true, (106331/250000)⟩⟩, ⟨.polynomial 60, [99, 18, 78], ⟨49, true, (185343/500000)⟩⟩, ⟨.polynomial 62, [21, 95, 88], ⟨235, true, (192519/500000)⟩⟩, ⟨.polynomial 63, [23, 95, 88], ⟨123, true, (310009/1000000)⟩⟩]
def state44 : List Endpoint := [⟨123, true, (310009/1000000)⟩, ⟨235, true, (192519/500000)⟩, ⟨49, true, (185343/500000)⟩, ⟨48, true, (106331/250000)⟩, ⟨45, true, (40767/125000)⟩, ⟨37, true, (17187/50000)⟩, ⟨25, true, (3553/10000)⟩, ⟨124, true, (707941/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 72, [11, 41, 81], ⟨249, true, (25963/62500)⟩⟩, ⟨.polynomial 64, [43, 97, 29], ⟨125, true, (264/625)⟩⟩, ⟨.polynomial 65, [98, 97, 33], ⟨129, true, (329247/1000000)⟩⟩, ⟨.polynomial 66, [13, 91, 84], ⟨349, true, (159541/500000)⟩⟩, ⟨.polynomial 67, [94, 92, 19], ⟨359, true, (301421/1000000)⟩⟩, ⟨.polynomial 69, [87, 86, 25], ⟨469, true, (326161/1000000)⟩⟩, ⟨.polynomial 73, [22, 85, 50], ⟨568, true, (66289/200000)⟩⟩, ⟨.polynomial 1, [11, 106, 110, 15, 81], ⟨56, true, (65371/500000)⟩⟩]
def state45 : List Endpoint := [⟨56, true, (65371/500000)⟩, ⟨568, true, (66289/200000)⟩, ⟨469, true, (326161/1000000)⟩, ⟨359, true, (301421/1000000)⟩, ⟨349, true, (159541/500000)⟩, ⟨129, true, (329247/1000000)⟩, ⟨125, true, (264/625)⟩, ⟨249, true, (25963/62500)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨56, true, (65371/500000)⟩, ⟨568, true, (66289/200000)⟩, ⟨469, true, (326161/1000000)⟩, ⟨359, true, (301421/1000000)⟩, ⟨349, true, (159541/500000)⟩, ⟨129, true, (329247/1000000)⟩, ⟨125, true, (264/625)⟩, ⟨249, true, (25963/62500)⟩, ⟨123, true, (310009/1000000)⟩, ⟨235, true, (192519/500000)⟩, ⟨49, true, (185343/500000)⟩, ⟨48, true, (106331/250000)⟩, ⟨37, true, (17187/50000)⟩, ⟨25, true, (3553/10000)⟩, ⟨124, true, (707941/1000000)⟩, ⟨58, true, (28251/40000)⟩, ⟨35, true, (28251/40000)⟩, ⟨347, true, (66541/500000)⟩, ⟨267, true, (108091/1000000)⟩, ⟨127, true, (361483/1000000)⟩, ⟨579, true, (115421/1000000)⟩, ⟨567, true, (4257/40000)⟩, ⟨146, false, (278053/500000)⟩, ⟨179, true, (2276/15625)⟩, ⟨237, true, (99519/500000)⟩, ⟨236, true, (124009/1000000)⟩, ⟨356, false, (77889/125000)⟩, ⟨15, true, (133747/1000000)⟩, ⟨146, true, (157983/500000)⟩, ⟨14, true, (355261/1000000)⟩, ⟨256, true, (26313/200000)⟩, ⟨358, true, (102897/1000000)⟩, ⟨149, true, (33591/250000)⟩, ⟨37, false, (631727/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (109173/125000)⟩, ⟨349, false, (38174251249/50000000000)⟩, ⟨134, false, (86447/100000)⟩, ⟨129, false, (280977853/500000000)⟩, ⟨125, false, (82182662611/100000000000)⟩, ⟨249, false, (1645214087/2000000000)⟩, ⟨124, false, (86447/100000)⟩, ⟨245, false, (2488135671/4000000000)⟩, ⟨235, false, (708021/1000000)⟩, ⟨58, false, (434953/500000)⟩, ⟨48, false, (91797/125000)⟩, ⟨45, false, (5102922321/8000000000)⟩, ⟨35, false, (109173/125000)⟩, ⟨29, false, (2677584643/5000000000)⟩, ⟨27, false, (533981168641/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13553/100000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4409/8000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (17228844607/31250000000)⟩, ⟨345, true, (15827/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 30, 31, 32, 33, 41, 42, 45, 50, 53, 54, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 2, [14, 66, 7, 67, 38], ⟨246, true, (92953/500000)⟩⟩, ⟨.polynomial 3, [79, 32, 17, 70, 44], ⟨38, true, (53143/500000)⟩⟩, ⟨.polynomial 6, [16, 55, 1, 56, 24], ⟨247, true, (149481/1000000)⟩⟩, ⟨.polynomial 8, [19, 54, 30, 6, 38], ⟨59, true, (30341/250000)⟩⟩, ⟨.polynomial 77, [20, 25, 4, 65, 30], ⟨57, true, (70071/500000)⟩⟩, ⟨.polynomial 74, [13, 37, 10, 69, 46], ⟨139, true, (64541/250000)⟩⟩, ⟨.polynomial 12, [20, 57, 11, 64, 45], ⟨149, true, (134409/1000000)⟩⟩, ⟨.polynomial 13, [5, 63, 22, 70, 52], ⟨358, true, (102901/1000000)⟩⟩]
def state46 : List Endpoint := [⟨358, true, (102901/1000000)⟩, ⟨149, true, (134409/1000000)⟩, ⟨139, true, (64541/250000)⟩, ⟨57, true, (70071/500000)⟩, ⟨59, true, (30341/250000)⟩, ⟨247, true, (149481/1000000)⟩, ⟨38, true, (53143/500000)⟩, ⟨246, true, (92953/500000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 75, [29, 19, 58, 82, 9, 81, 54], ⟨678, true, (132847/1000000)⟩⟩, ⟨.polynomial 18, [38, 77, 63, 22, 82, 15, 51], ⟨17, true, (42347/250000)⟩⟩, ⟨.polynomial 19, [38, 78, 63, 16, 64, 40, 52], ⟨167, true, (65031/500000)⟩⟩, ⟨.polynomial 70, [85, 16, 13, 88, 21, 78, 52], ⟨69, true, (110387/1000000)⟩⟩, ⟨.polynomial 21, [74, 78, 63, 37, 15, 79, 46], ⟨256, true, (65811/500000)⟩⟩, ⟨.polynomial 76, [64, 37, 7, 81, 16, 32, 48], ⟨279, true, (86719/500000)⟩⟩, ⟨.polynomial 26, [28, 73, 7, 38, 19, 31, 54], ⟨137, true, (165823/1000000)⟩⟩, ⟨.polynomial 27, [29, 35, 8, 83, 20, 72, 55], ⟨157, true, (607/4000)⟩⟩]
def state47 : List Endpoint := [⟨157, true, (607/4000)⟩, ⟨137, true, (165823/1000000)⟩, ⟨279, true, (86719/500000)⟩, ⟨256, true, (65811/500000)⟩, ⟨69, true, (110387/1000000)⟩, ⟨167, true, (65031/500000)⟩, ⟨17, true, (42347/250000)⟩, ⟨678, true, (132847/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 71, [92, 4, 82], ⟨29, true, (296387/1000000)⟩⟩, ⟨.polynomial 35, [90, 12, 74], ⟨45, true, (163071/500000)⟩⟩, ⟨.polynomial 36, [91, 8, 72], ⟨14, true, (88847/250000)⟩⟩, ⟨.polynomial 39, [90, 89, 10], ⟨78, true, (318847/1000000)⟩⟩, ⟨.polynomial 42, [17, 6, 72], ⟨249, true, (415919/1000000)⟩⟩, ⟨.polynomial 46, [75, 74, 10], ⟨146, true, (158031/500000)⟩⟩, ⟨.polynomial 79, [43, 72, 13], ⟨568, true, (20767/62500)⟩⟩, ⟨.polynomial 47, [4, 69], ⟨15, true, (66897/500000)⟩⟩]
def state48 : List Endpoint := [⟨15, true, (66897/500000)⟩, ⟨568, true, (20767/62500)⟩, ⟨146, true, (158031/500000)⟩, ⟨249, true, (415919/1000000)⟩, ⟨78, true, (318847/1000000)⟩, ⟨14, true, (88847/250000)⟩, ⟨45, true, (163071/500000)⟩, ⟨29, true, (296387/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 48, [33, 66], ⟨234, true, (37729/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [74, 43, 96, 101, 97, 30, 48], ⟨169, true, (143317/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [74, 92, 14, 102, 42, 35, 29], ⟨356, true, (77793/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [75, 93, 15, 103, 39, 51, 86], ⟨367, true, (79201/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [75, 1, 28, 103, 39, 91, 84], ⟨468, true, (241001/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [62, 1, 100, 104, 5, 91, 13], ⟨156, true, (98937/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [63, 2, 101, 105, 26, 33, 50], ⟨569, true, (144293/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [76, 2, 101, 105, 13, 46], ⟨56, true, (130743/1000000)⟩⟩]
def state49 : List Endpoint := [⟨56, true, (130743/1000000)⟩, ⟨569, true, (144293/1000000)⟩, ⟨156, true, (98937/500000)⟩, ⟨468, true, (241001/1000000)⟩, ⟨367, true, (79201/500000)⟩, ⟨356, true, (77793/200000)⟩, ⟨169, true, (143317/1000000)⟩, ⟨234, true, (37729/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [77, 3, 102, 106, 79, 97, 24], ⟨356, false, (623111/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [77, 10, 103, 1, 111, 42, 102], ⟨236, true, (124221/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [78, 84, 14, 29, 112, 43, 103], ⟨237, true, (5001/25000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [78, 96, 103, 0, 40, 29, 86], ⟨179, true, (72863/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [78, 93, 104, 33, 19, 46, 32], ⟨79, true, (184807/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [79, 94, 105, 34, 103, 39, 6], ⟨679, true, (70093/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [76, 12, 104, 105, 52, 17], ⟨246, true, (185991/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [77, 13, 105, 106, 14, 103, 43], ⟨346, true, (245011/1000000)⟩⟩]
def state50 : List Endpoint := [⟨346, true, (245011/1000000)⟩, ⟨246, true, (185991/1000000)⟩, ⟨679, true, (70093/500000)⟩, ⟨79, true, (184807/1000000)⟩, ⟨179, true, (72863/500000)⟩, ⟨237, true, (5001/25000)⟩, ⟨236, true, (124221/1000000)⟩, ⟨356, false, (623111/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨346, true, (245011/1000000)⟩, ⟨246, true, (185991/1000000)⟩, ⟨679, true, (70093/500000)⟩, ⟨79, true, (184807/1000000)⟩, ⟨179, true, (72863/500000)⟩, ⟨237, true, (5001/25000)⟩, ⟨236, true, (124221/1000000)⟩, ⟨356, false, (623111/1000000)⟩, ⟨56, true, (130743/1000000)⟩, ⟨156, true, (98937/500000)⟩, ⟨468, true, (241001/1000000)⟩, ⟨367, true, (79201/500000)⟩, ⟨169, true, (143317/1000000)⟩, ⟨15, true, (66897/500000)⟩, ⟨146, true, (158031/500000)⟩, ⟨14, true, (88847/250000)⟩, ⟨157, true, (607/4000)⟩, ⟨137, true, (165823/1000000)⟩, ⟨279, true, (86719/500000)⟩, ⟨256, true, (65811/500000)⟩, ⟨167, true, (65031/500000)⟩, ⟨678, true, (132847/1000000)⟩, ⟨149, true, (134409/1000000)⟩, ⟨359, true, (301421/1000000)⟩, ⟨129, true, (329247/1000000)⟩, ⟨123, true, (310009/1000000)⟩, ⟨124, true, (707941/1000000)⟩, ⟨35, true, (28251/40000)⟩, ⟨347, true, (66541/500000)⟩, ⟨579, true, (115421/1000000)⟩, ⟨37, false, (631727/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (109173/125000)⟩, ⟨349, false, (38174251249/50000000000)⟩, ⟨134, false, (86447/100000)⟩, ⟨129, false, (280977853/500000000)⟩, ⟨125, false, (82182662611/100000000000)⟩, ⟨249, false, (1645214087/2000000000)⟩, ⟨124, false, (86447/100000)⟩, ⟨245, false, (2488135671/4000000000)⟩, ⟨235, false, (708021/1000000)⟩, ⟨58, false, (434953/500000)⟩, ⟨48, false, (91797/125000)⟩, ⟨45, false, (5102922321/8000000000)⟩, ⟨35, false, (109173/125000)⟩, ⟨29, false, (2677584643/5000000000)⟩, ⟨27, false, (533981168641/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13553/100000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4409/8000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (17228844607/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 16, 18, 21, 24, 25, 26, 27, 29, 31, 33, 43, 45, 48, 54, 56, 57, 60, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [35, 12, 62, 63, 38, 22], ⟨146, false, (278049/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [36, 13, 63, 64, 65, 17, 30], ⟨567, true, (106433/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [36, 53, 19, 30, 25, 54, 50], ⟨579, true, (57711/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [36, 52, 59, 31, 28, 29, 27], ⟨127, true, (180917/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [37, 53, 60, 32, 10, 5, 66], ⟨267, true, (10813/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [12, 3, 16, 63, 32, 13], ⟨57, true, (140151/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [5, 26, 56, 57, 32, 7], ⟨247, true, (74749/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [6, 27, 57, 58, 68, 7], ⟨347, true, (16647/125000)⟩⟩]
def state51 : List Endpoint := [⟨347, true, (16647/125000)⟩, ⟨247, true, (74749/500000)⟩, ⟨57, true, (140151/1000000)⟩, ⟨267, true, (10813/100000)⟩, ⟨127, true, (180917/500000)⟩, ⟨579, true, (57711/500000)⟩, ⟨567, true, (106433/1000000)⟩, ⟨146, false, (278049/500000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 51, [75, 6], ⟨35, true, (706283/1000000)⟩⟩, ⟨.polynomial 52, [76, 7], ⟨58, true, (706283/1000000)⟩⟩, ⟨.polynomial 53, [5, 60], ⟨124, true, (35399/50000)⟩⟩, ⟨.polynomial 54, [83, 19, 30], ⟨25, true, (71073/200000)⟩⟩, ⟨.polynomial 56, [83, 79, 23], ⟨37, true, (172201/500000)⟩⟩, ⟨.polynomial 57, [82, 7, 67], ⟨45, true, (326151/1000000)⟩⟩, ⟨.polynomial 59, [84, 80, 24], ⟨48, true, (427001/1000000)⟩⟩, ⟨.polynomial 60, [84, 18, 64], ⟨49, true, (370807/1000000)⟩⟩]
def state52 : List Endpoint := [⟨49, true, (370807/1000000)⟩, ⟨48, true, (427001/1000000)⟩, ⟨45, true, (326151/1000000)⟩, ⟨37, true, (172201/500000)⟩, ⟨25, true, (71073/200000)⟩, ⟨124, true, (35399/50000)⟩, ⟨58, true, (706283/1000000)⟩, ⟨35, true, (706283/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 62, [21, 80, 74], ⟨235, true, (9651/25000)⟩⟩, ⟨.polynomial 63, [23, 80, 74], ⟨123, true, (310221/1000000)⟩⟩, ⟨.polynomial 72, [11, 36, 67], ⟨249, true, (6499/15625)⟩⟩, ⟨.polynomial 64, [38, 82, 28], ⟨125, true, (13203/31250)⟩⟩, ⟨.polynomial 65, [83, 82, 32], ⟨129, true, (329317/1000000)⟩⟩, ⟨.polynomial 66, [13, 77, 70], ⟨349, true, (39897/125000)⟩⟩, ⟨.polynomial 67, [80, 78, 19], ⟨359, true, (150711/500000)⟩⟩, ⟨.polynomial 69, [73, 72, 25], ⟨469, true, (163093/500000)⟩⟩]
def state53 : List Endpoint := [⟨469, true, (163093/500000)⟩, ⟨359, true, (150711/500000)⟩, ⟨349, true, (39897/125000)⟩, ⟨129, true, (329317/1000000)⟩, ⟨125, true, (13203/31250)⟩, ⟨249, true, (6499/15625)⟩, ⟨123, true, (310221/1000000)⟩, ⟨235, true, (9651/25000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 73, [22, 71, 45], ⟨568, true, (8307/25000)⟩⟩, ⟨.polynomial 1, [11, 91, 95, 15, 67], ⟨56, true, (26149/200000)⟩⟩, ⟨.polynomial 2, [15, 88, 7, 89, 61], ⟨246, true, (93/500)⟩⟩, ⟨.polynomial 6, [16, 77, 0, 78, 26], ⟨247, true, (74753/500000)⟩⟩, ⟨.polynomial 8, [19, 76, 41, 5, 60], ⟨59, true, (121381/1000000)⟩⟩, ⟨.polynomial 77, [20, 27, 3, 87, 36], ⟨57, true, (140153/1000000)⟩⟩, ⟨.polynomial 74, [12, 52, 9, 91, 68], ⟨139, true, (129129/500000)⟩⟩, ⟨.polynomial 12, [20, 79, 10, 86, 67], ⟨149, true, (5377/40000)⟩⟩]
def state54 : List Endpoint := [⟨149, true, (5377/40000)⟩, ⟨139, true, (129129/500000)⟩, ⟨57, true, (140153/1000000)⟩, ⟨59, true, (121381/1000000)⟩, ⟨247, true, (74753/500000)⟩, ⟨246, true, (93/500)⟩, ⟨56, true, (26149/200000)⟩, ⟨568, true, (8307/25000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨149, true, (5377/40000)⟩, ⟨139, true, (129129/500000)⟩, ⟨57, true, (140153/1000000)⟩, ⟨59, true, (121381/1000000)⟩, ⟨247, true, (74753/500000)⟩, ⟨56, true, (26149/200000)⟩, ⟨568, true, (8307/25000)⟩, ⟨469, true, (163093/500000)⟩, ⟨359, true, (150711/500000)⟩, ⟨349, true, (39897/125000)⟩, ⟨129, true, (329317/1000000)⟩, ⟨125, true, (13203/31250)⟩, ⟨123, true, (310221/1000000)⟩, ⟨235, true, (9651/25000)⟩, ⟨49, true, (370807/1000000)⟩, ⟨48, true, (427001/1000000)⟩, ⟨37, true, (172201/500000)⟩, ⟨25, true, (71073/200000)⟩, ⟨124, true, (35399/50000)⟩, ⟨35, true, (706283/1000000)⟩, ⟨347, true, (16647/125000)⟩, ⟨267, true, (10813/100000)⟩, ⟨127, true, (180917/500000)⟩, ⟨579, true, (57711/500000)⟩, ⟨567, true, (106433/1000000)⟩, ⟨179, true, (72863/500000)⟩, ⟨237, true, (5001/25000)⟩, ⟨236, true, (124221/1000000)⟩, ⟨356, false, (623111/1000000)⟩, ⟨146, true, (158031/500000)⟩, ⟨14, true, (88847/250000)⟩, ⟨256, true, (65811/500000)⟩, ⟨37, false, (631727/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (109173/125000)⟩, ⟨349, false, (38174251249/50000000000)⟩, ⟨129, false, (280977853/500000000)⟩, ⟨125, false, (82182662611/100000000000)⟩, ⟨249, false, (1645214087/2000000000)⟩, ⟨124, false, (86447/100000)⟩, ⟨245, false, (2488135671/4000000000)⟩, ⟨235, false, (708021/1000000)⟩, ⟨58, false, (434953/500000)⟩, ⟨48, false, (91797/125000)⟩, ⟨45, false, (5102922321/8000000000)⟩, ⟨35, false, (109173/125000)⟩, ⟨29, false, (2677584643/5000000000)⟩, ⟨27, false, (533981168641/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13553/100000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4409/8000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (17228844607/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 23, 24, 27, 28, 29, 30, 36, 37, 38, 39, 46, 47, 51, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 75, [24, 15, 48, 70, 6, 69, 44], ⟨678, true, (133253/1000000)⟩⟩, ⟨.polynomial 18, [31, 65, 53, 18, 70, 12, 41], ⟨17, true, (169431/1000000)⟩⟩, ⟨.polynomial 19, [31, 66, 53, 13, 54, 33, 42], ⟨167, true, (1301/10000)⟩⟩, ⟨.polynomial 70, [73, 13, 10, 76, 17, 66, 42], ⟨69, true, (11041/100000)⟩⟩, ⟨.polynomial 21, [63, 66, 53, 31, 12, 67, 37], ⟨256, true, (131651/1000000)⟩⟩, ⟨.polynomial 76, [54, 31, 6, 69, 13, 27, 39], ⟨279, true, (43419/250000)⟩⟩, ⟨.polynomial 27, [24, 29, 6, 70, 16, 60, 44], ⟨157, true, (75883/500000)⟩⟩, ⟨.polynomial 31, [79, 12, 2], ⟨25, true, (88849/250000)⟩⟩]
def state55 : List Endpoint := [⟨25, true, (88849/250000)⟩, ⟨157, true, (75883/500000)⟩, ⟨279, true, (43419/250000)⟩, ⟨256, true, (131651/1000000)⟩, ⟨69, true, (11041/100000)⟩, ⟨167, true, (1301/10000)⟩, ⟨17, true, (169431/1000000)⟩, ⟨678, true, (133253/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 71, [80, 4, 70], ⟨29, true, (29641/100000)⟩⟩, ⟨.polynomial 36, [78, 7, 61], ⟨14, true, (355431/1000000)⟩⟩, ⟨.polynomial 39, [77, 76, 9], ⟨78, true, (319253/1000000)⟩⟩, ⟨.polynomial 42, [15, 5, 61], ⟨249, true, (208091/500000)⟩⟩, ⟨.polynomial 46, [64, 63, 9], ⟨146, true, (3161/10000)⟩⟩, ⟨.polynomial 79, [37, 61, 12], ⟨568, true, (166343/500000)⟩⟩, ⟨.polynomial 47, [4, 58], ⟨15, true, (133811/1000000)⟩⟩, ⟨.polynomial 48, [28, 55], ⟨234, true, (37827/250000)⟩⟩]
def state56 : List Endpoint := [⟨234, true, (37827/250000)⟩, ⟨15, true, (133811/1000000)⟩, ⟨568, true, (166343/500000)⟩, ⟨146, true, (3161/10000)⟩, ⟨249, true, (208091/500000)⟩, ⟨78, true, (319253/1000000)⟩, ⟨14, true, (355431/1000000)⟩, ⟨29, true, (29641/100000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [63, 37, 83, 88, 84, 26, 41], ⟨169, true, (7167/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [63, 79, 13, 89, 36, 30, 25], ⟨356, true, (389177/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [64, 80, 14, 90, 34, 44, 74], ⟨367, true, (19841/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [64, 1, 24, 90, 34, 79, 72], ⟨468, true, (241829/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [52, 1, 87, 91, 5, 79, 13], ⟨156, true, (197889/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [53, 2, 88, 92, 24, 29, 44], ⟨569, true, (144301/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [64, 8, 88, 27, 96, 35, 87], ⟨236, true, (15541/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [65, 71, 12, 25, 97, 36, 88], ⟨237, true, (6267/31250)⟩⟩]
def state57 : List Endpoint := [⟨237, true, (6267/31250)⟩, ⟨236, true, (15541/125000)⟩, ⟨569, true, (144301/1000000)⟩, ⟨156, true, (197889/1000000)⟩, ⟨468, true, (241829/1000000)⟩, ⟨367, true, (19841/125000)⟩, ⟨356, true, (389177/1000000)⟩, ⟨169, true, (7167/50000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [65, 82, 88, 0, 34, 25, 73], ⟨179, true, (145747/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [65, 79, 89, 29, 16, 39, 28], ⟨79, true, (184841/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [66, 80, 90, 30, 88, 33, 4], ⟨679, true, (140193/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [63, 10, 89, 90, 45, 15], ⟨246, true, (186041/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [64, 11, 90, 91, 12, 89, 37], ⟨346, true, (30661/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [65, 12, 91, 92, 68, 29], ⟨146, false, (8689/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [66, 13, 92, 93, 94, 23, 53], ⟨567, true, (26609/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [66, 81, 87, 51, 43, 49, 41], ⟨127, true, (181001/500000)⟩⟩]
def state58 : List Endpoint := [⟨127, true, (181001/500000)⟩, ⟨567, true, (26609/250000)⟩, ⟨146, false, (8689/15625)⟩, ⟨346, true, (30661/125000)⟩, ⟨246, true, (186041/1000000)⟩, ⟨679, true, (140193/1000000)⟩, ⟨79, true, (184841/1000000)⟩, ⟨179, true, (145747/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨127, true, (181001/500000)⟩, ⟨567, true, (26609/250000)⟩, ⟨146, false, (8689/15625)⟩, ⟨346, true, (30661/125000)⟩, ⟨246, true, (186041/1000000)⟩, ⟨679, true, (140193/1000000)⟩, ⟨79, true, (184841/1000000)⟩, ⟨179, true, (145747/1000000)⟩, ⟨237, true, (6267/31250)⟩, ⟨236, true, (15541/125000)⟩, ⟨156, true, (197889/1000000)⟩, ⟨468, true, (241829/1000000)⟩, ⟨367, true, (19841/125000)⟩, ⟨169, true, (7167/50000)⟩, ⟨15, true, (133811/1000000)⟩, ⟨146, true, (3161/10000)⟩, ⟨14, true, (355431/1000000)⟩, ⟨25, true, (88849/250000)⟩, ⟨279, true, (43419/250000)⟩, ⟨256, true, (131651/1000000)⟩, ⟨167, true, (1301/10000)⟩, ⟨678, true, (133253/1000000)⟩, ⟨149, true, (5377/40000)⟩, ⟨56, true, (26149/200000)⟩, ⟨359, true, (150711/500000)⟩, ⟨124, true, (35399/50000)⟩, ⟨35, true, (706283/1000000)⟩, ⟨347, true, (16647/125000)⟩, ⟨579, true, (57711/500000)⟩, ⟨356, false, (623111/1000000)⟩, ⟨37, false, (631727/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (109173/125000)⟩, ⟨349, false, (38174251249/50000000000)⟩, ⟨129, false, (280977853/500000000)⟩, ⟨125, false, (82182662611/100000000000)⟩, ⟨249, false, (1645214087/2000000000)⟩, ⟨124, false, (86447/100000)⟩, ⟨245, false, (2488135671/4000000000)⟩, ⟨235, false, (708021/1000000)⟩, ⟨58, false, (434953/500000)⟩, ⟨48, false, (91797/125000)⟩, ⟨45, false, (5102922321/8000000000)⟩, ⟨35, false, (109173/125000)⟩, ⟨29, false, (2677584643/5000000000)⟩, ⟨27, false, (533981168641/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13553/100000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4409/8000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (17228844607/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 17, 19, 22, 24, 26, 27, 29, 31, 32, 37, 40, 50, 51, 52, 55, 60, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [33, 48, 54, 27, 9, 4, 60], ⟨267, true, (108149/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [30, 2, 13, 57, 27, 24], ⟨57, true, (35039/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 22, 51, 52, 27, 6], ⟨247, true, (149513/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [5, 23, 52, 53, 62, 6], ⟨347, true, (133223/1000000)⟩⟩, ⟨.polynomial 51, [69, 5], ⟨35, true, (353143/500000)⟩⟩, ⟨.polynomial 52, [70, 6], ⟨58, true, (353143/500000)⟩⟩, ⟨.polynomial 53, [5, 55], ⟨124, true, (707999/1000000)⟩⟩, ⟨.polynomial 56, [76, 72, 19], ⟨37, true, (43091/125000)⟩⟩]
def state59 : List Endpoint := [⟨37, true, (43091/125000)⟩, ⟨124, true, (707999/1000000)⟩, ⟨58, true, (353143/500000)⟩, ⟨35, true, (353143/500000)⟩, ⟨347, true, (133223/1000000)⟩, ⟨247, true, (149513/1000000)⟩, ⟨57, true, (35039/250000)⟩, ⟨267, true, (108149/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 57, [75, 6, 60], ⟨45, true, (81539/250000)⟩⟩, ⟨.polynomial 59, [77, 73, 20], ⟨48, true, (427829/1000000)⟩⟩, ⟨.polynomial 60, [77, 16, 58], ⟨49, true, (370841/1000000)⟩⟩, ⟨.polynomial 62, [19, 73, 67], ⟨235, true, (24159/62500)⟩⟩, ⟨.polynomial 63, [21, 73, 67], ⟨123, true, (38791/125000)⟩⟩, ⟨.polynomial 72, [10, 31, 61], ⟨249, true, (416189/1000000)⟩⟩, ⟨.polynomial 64, [33, 75, 24], ⟨125, true, (21127/50000)⟩⟩, ⟨.polynomial 65, [76, 75, 28], ⟨129, true, (16467/50000)⟩⟩]
def state60 : List Endpoint := [⟨129, true, (16467/50000)⟩, ⟨125, true, (21127/50000)⟩, ⟨249, true, (416189/1000000)⟩, ⟨123, true, (38791/125000)⟩, ⟨235, true, (24159/62500)⟩, ⟨49, true, (370841/1000000)⟩, ⟨48, true, (427829/1000000)⟩, ⟨45, true, (81539/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 66, [12, 70, 64], ⟨349, true, (319223/1000000)⟩⟩, ⟨.polynomial 69, [66, 65, 22], ⟨469, true, (326193/1000000)⟩⟩, ⟨.polynomial 73, [19, 64, 39], ⟨568, true, (332689/1000000)⟩⟩, ⟨.polynomial 1, [10, 83, 87, 13, 60], ⟨56, true, (65373/500000)⟩⟩, ⟨.polynomial 2, [13, 80, 6, 81, 54], ⟨246, true, (37209/200000)⟩⟩, ⟨.polynomial 6, [14, 70, 0, 71, 23], ⟨247, true, (149517/1000000)⟩⟩, ⟨.polynomial 8, [17, 69, 36, 46, 54], ⟨59, true, (121387/1000000)⟩⟩, ⟨.polynomial 77, [18, 24, 3, 79, 52], ⟨57, true, (140157/1000000)⟩⟩]
def state61 : List Endpoint := [⟨57, true, (140157/1000000)⟩, ⟨59, true, (121387/1000000)⟩, ⟨247, true, (149517/1000000)⟩, ⟨246, true, (37209/200000)⟩, ⟨56, true, (65373/500000)⟩, ⟨568, true, (332689/1000000)⟩, ⟨469, true, (326193/1000000)⟩, ⟨349, true, (319223/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 74, [11, 46, 8, 83, 61], ⟨139, true, (51659/200000)⟩⟩, ⟨.polynomial 12, [18, 72, 9, 78, 60], ⟨149, true, (134431/1000000)⟩⟩, ⟨.polynomial 75, [27, 16, 72, 94, 7, 93, 68], ⟨678, true, (133453/1000000)⟩⟩, ⟨.polynomial 18, [43, 89, 77, 44, 94, 12, 65], ⟨17, true, (169449/1000000)⟩⟩, ⟨.polynomial 19, [43, 90, 77, 13, 78, 47, 66], ⟨167, true, (32529/250000)⟩⟩, ⟨.polynomial 70, [97, 13, 11, 100, 18, 90, 66], ⟨69, true, (110417/1000000)⟩⟩, ⟨.polynomial 21, [87, 90, 77, 39, 54, 91, 61], ⟨256, true, (26333/200000)⟩⟩, ⟨.polynomial 76, [78, 39, 6, 93, 55, 31, 63], ⟨279, true, (5431/31250)⟩⟩]
def state62 : List Endpoint := [⟨279, true, (5431/31250)⟩, ⟨256, true, (26333/200000)⟩, ⟨69, true, (110417/1000000)⟩, ⟨167, true, (32529/250000)⟩, ⟨17, true, (169449/1000000)⟩, ⟨678, true, (133453/1000000)⟩, ⟨149, true, (134431/1000000)⟩, ⟨139, true, (51659/200000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨279, true, (5431/31250)⟩, ⟨256, true, (26333/200000)⟩, ⟨69, true, (110417/1000000)⟩, ⟨167, true, (32529/250000)⟩, ⟨17, true, (169449/1000000)⟩, ⟨678, true, (133453/1000000)⟩, ⟨149, true, (134431/1000000)⟩, ⟨139, true, (51659/200000)⟩, ⟨57, true, (140157/1000000)⟩, ⟨59, true, (121387/1000000)⟩, ⟨247, true, (149517/1000000)⟩, ⟨56, true, (65373/500000)⟩, ⟨469, true, (326193/1000000)⟩, ⟨349, true, (319223/1000000)⟩, ⟨129, true, (16467/50000)⟩, ⟨123, true, (38791/125000)⟩, ⟨235, true, (24159/62500)⟩, ⟨49, true, (370841/1000000)⟩, ⟨48, true, (427829/1000000)⟩, ⟨37, true, (43091/125000)⟩, ⟨124, true, (707999/1000000)⟩, ⟨35, true, (353143/500000)⟩, ⟨347, true, (133223/1000000)⟩, ⟨267, true, (108149/1000000)⟩, ⟨567, true, (26609/250000)⟩, ⟨179, true, (145747/1000000)⟩, ⟨237, true, (6267/31250)⟩, ⟨359, true, (150711/500000)⟩, ⟨579, true, (57711/500000)⟩, ⟨356, false, (623111/1000000)⟩, ⟨37, false, (631727/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (109173/125000)⟩, ⟨349, false, (38174251249/50000000000)⟩, ⟨129, false, (280977853/500000000)⟩, ⟨125, false, (82182662611/100000000000)⟩, ⟨249, false, (1645214087/2000000000)⟩, ⟨124, false, (86447/100000)⟩, ⟨245, false, (2488135671/4000000000)⟩, ⟨235, false, (708021/1000000)⟩, ⟨58, false, (434953/500000)⟩, ⟨45, false, (5102922321/8000000000)⟩, ⟨35, false, (109173/125000)⟩, ⟨29, false, (2677584643/5000000000)⟩, ⟨27, false, (533981168641/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13553/100000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4409/8000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (17228844607/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 19, 20, 21, 22, 24, 25, 27, 28, 31, 33, 39, 40, 56, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 27, [20, 28, 6, 61, 14, 51, 36], ⟨157, true, (37943/250000)⟩⟩, ⟨.polynomial 31, [70, 12, 2], ⟨25, true, (355411/1000000)⟩⟩, ⟨.polynomial 71, [71, 4, 61], ⟨29, true, (296417/1000000)⟩⟩, ⟨.polynomial 36, [69, 7, 52], ⟨14, true, (355449/1000000)⟩⟩, ⟨.polynomial 39, [68, 67, 9], ⟨78, true, (319453/1000000)⟩⟩, ⟨.polynomial 42, [15, 5, 52], ⟨249, true, (416309/1000000)⟩⟩, ⟨.polynomial 46, [55, 54, 9], ⟨146, true, (79029/250000)⟩⟩, ⟨.polynomial 79, [31, 52, 12], ⟨568, true, (332889/1000000)⟩⟩]
def state63 : List Endpoint := [⟨568, true, (332889/1000000)⟩, ⟨146, true, (79029/250000)⟩, ⟨249, true, (416309/1000000)⟩, ⟨78, true, (319453/1000000)⟩, ⟨14, true, (355449/1000000)⟩, ⟨29, true, (296417/1000000)⟩, ⟨25, true, (355411/1000000)⟩, ⟨157, true, (37943/250000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 47, [4, 49], ⟨15, true, (133817/1000000)⟩⟩, ⟨.polynomial 48, [25, 47], ⟨234, true, (75753/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [54, 33, 74, 79, 75, 24, 35], ⟨169, true, (35837/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [54, 70, 13, 80, 32, 27, 38], ⟨356, true, (389283/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [55, 71, 14, 81, 31, 38, 65], ⟨367, true, (15889/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [55, 1, 24, 81, 31, 70, 63], ⟨468, true, (242239/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [44, 1, 78, 82, 5, 70, 13], ⟨156, true, (98947/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [45, 2, 79, 83, 24, 42, 43], ⟨569, true, (9019/62500)⟩⟩]
def state64 : List Endpoint := [⟨569, true, (9019/62500)⟩, ⟨156, true, (98947/500000)⟩, ⟨468, true, (242239/1000000)⟩, ⟨367, true, (15889/100000)⟩, ⟨356, true, (389283/1000000)⟩, ⟨169, true, (35837/250000)⟩, ⟨234, true, (75753/500000)⟩, ⟨15, true, (133817/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [56, 8, 79, 27, 87, 32, 78], ⟨236, true, (62191/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [57, 62, 12, 25, 88, 33, 79], ⟨237, true, (200797/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [57, 73, 79, 0, 32, 25, 64], ⟨179, true, (29151/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [57, 70, 80, 29, 16, 36, 28], ⟨79, true, (184851/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [58, 71, 81, 30, 79, 32, 4], ⟨679, true, (35049/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [55, 10, 80, 81, 41, 15], ⟨246, true, (37213/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [56, 11, 81, 82, 12, 80, 35], ⟨346, true, (245429/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [57, 12, 82, 83, 60, 29], ⟨146, false, (111219/200000)⟩⟩]
def state65 : List Endpoint := [⟨146, false, (111219/200000)⟩, ⟨346, true, (245429/1000000)⟩, ⟨246, true, (37213/200000)⟩, ⟨679, true, (35049/250000)⟩, ⟨79, true, (184851/1000000)⟩, ⟨179, true, (29151/200000)⟩, ⟨237, true, (200797/1000000)⟩, ⟨236, true, (62191/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [58, 13, 83, 84, 85, 23, 52], ⟨567, true, (106437/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [58, 72, 78, 47, 40, 45, 39], ⟨127, true, (72417/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [59, 73, 79, 48, 9, 4, 85], ⟨267, true, (54079/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [56, 2, 14, 82, 48, 38], ⟨57, true, (70079/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 31, 76, 77, 48, 6], ⟨247, true, (149521/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [5, 32, 77, 78, 87, 6], ⟨347, true, (66623/500000)⟩⟩, ⟨.polynomial 51, [94, 5], ⟨35, true, (706287/1000000)⟩⟩, ⟨.polynomial 52, [95, 6], ⟨58, true, (706287/1000000)⟩⟩]
def state66 : List Endpoint := [⟨58, true, (706287/1000000)⟩, ⟨35, true, (706287/1000000)⟩, ⟨347, true, (66623/500000)⟩, ⟨247, true, (149521/1000000)⟩, ⟨57, true, (70079/500000)⟩, ⟨267, true, (54079/500000)⟩, ⟨127, true, (72417/200000)⟩, ⟨567, true, (106437/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨58, true, (706287/1000000)⟩, ⟨35, true, (706287/1000000)⟩, ⟨347, true, (66623/500000)⟩, ⟨247, true, (149521/1000000)⟩, ⟨57, true, (70079/500000)⟩, ⟨267, true, (54079/500000)⟩, ⟨127, true, (72417/200000)⟩, ⟨567, true, (106437/1000000)⟩, ⟨146, false, (111219/200000)⟩, ⟨679, true, (35049/250000)⟩, ⟨79, true, (184851/1000000)⟩, ⟨179, true, (29151/200000)⟩, ⟨237, true, (200797/1000000)⟩, ⟨236, true, (62191/500000)⟩, ⟨156, true, (98947/500000)⟩, ⟨468, true, (242239/1000000)⟩, ⟨367, true, (15889/100000)⟩, ⟨169, true, (35837/250000)⟩, ⟨146, true, (79029/250000)⟩, ⟨14, true, (355449/1000000)⟩, ⟨25, true, (355411/1000000)⟩, ⟨279, true, (5431/31250)⟩, ⟨256, true, (26333/200000)⟩, ⟨678, true, (133453/1000000)⟩, ⟨149, true, (134431/1000000)⟩, ⟨56, true, (65373/500000)⟩, ⟨359, true, (150711/500000)⟩, ⟨579, true, (57711/500000)⟩, ⟨37, false, (631727/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (109173/125000)⟩, ⟨349, false, (38174251249/50000000000)⟩, ⟨129, false, (280977853/500000000)⟩, ⟨125, false, (82182662611/100000000000)⟩, ⟨249, false, (1645214087/2000000000)⟩, ⟨124, false, (86447/100000)⟩, ⟨245, false, (2488135671/4000000000)⟩, ⟨58, false, (434953/500000)⟩, ⟨45, false, (5102922321/8000000000)⟩, ⟨35, false, (109173/125000)⟩, ⟨29, false, (2677584643/5000000000)⟩, ⟨27, false, (533981168641/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13553/100000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4409/8000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (17228844607/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 17, 18, 19, 21, 25, 28, 30, 32, 33, 37, 38, 43, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 53, [5, 45], ⟨124, true, (88501/125000)⟩⟩, ⟨.polynomial 56, [66, 62, 17], ⟨37, true, (34489/100000)⟩⟩, ⟨.polynomial 59, [66, 62, 17], ⟨48, true, (428239/1000000)⟩⟩, ⟨.polynomial 60, [66, 13, 47], ⟨49, true, (370851/1000000)⟩⟩, ⟨.polynomial 62, [16, 62, 56], ⟨235, true, (386797/1000000)⟩⟩, ⟨.polynomial 63, [18, 62, 56], ⟨123, true, (155191/500000)⟩⟩, ⟨.polynomial 72, [9, 27, 50], ⟨249, true, (416313/1000000)⟩⟩, ⟨.polynomial 64, [29, 64, 21], ⟨125, true, (422559/1000000)⟩⟩]
def state67 : List Endpoint := [⟨125, true, (422559/1000000)⟩, ⟨249, true, (416313/1000000)⟩, ⟨123, true, (155191/500000)⟩, ⟨235, true, (386797/1000000)⟩, ⟨49, true, (370851/1000000)⟩, ⟨48, true, (428239/1000000)⟩, ⟨37, true, (34489/100000)⟩, ⟨124, true, (88501/125000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 65, [65, 64, 25], ⟨129, true, (82337/250000)⟩⟩, ⟨.polynomial 66, [11, 59, 53], ⟨349, true, (159623/500000)⟩⟩, ⟨.polynomial 69, [55, 54, 19], ⟨469, true, (81549/250000)⟩⟩, ⟨.polynomial 73, [18, 53, 34], ⟨568, true, (33289/100000)⟩⟩, ⟨.polynomial 2, [11, 68, 5, 69, 44], ⟨246, true, (186067/1000000)⟩⟩, ⟨.polynomial 6, [12, 58, 0, 59, 21], ⟨247, true, (74761/500000)⟩⟩, ⟨.polynomial 74, [8, 38, 5, 69, 49], ⟨139, true, (25831/100000)⟩⟩, ⟨.polynomial 12, [14, 58, 6, 64, 48], ⟨149, true, (134433/1000000)⟩⟩]
def state68 : List Endpoint := [⟨149, true, (134433/1000000)⟩, ⟨139, true, (25831/100000)⟩, ⟨247, true, (74761/500000)⟩, ⟨246, true, (186067/1000000)⟩, ⟨568, true, (33289/100000)⟩, ⟨469, true, (81549/250000)⟩, ⟨349, true, (159623/500000)⟩, ⟨129, true, (82337/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 75, [23, 13, 58, 80, 4, 79, 54], ⟨678, true, (8347/62500)⟩⟩, ⟨.polynomial 18, [36, 75, 63, 37, 80, 9, 53], ⟨17, true, (10591/62500)⟩⟩, ⟨.polynomial 19, [36, 76, 63, 10, 64, 40, 54], ⟨167, true, (32531/250000)⟩⟩, ⟨.polynomial 70, [83, 10, 8, 86, 15, 76, 54], ⟨69, true, (110419/1000000)⟩⟩, ⟨.polynomial 21, [73, 76, 63, 33, 46, 77, 49], ⟨256, true, (131673/1000000)⟩⟩, ⟨.polynomial 76, [64, 33, 6, 79, 47, 27, 51], ⟨279, true, (173849/1000000)⟩⟩, ⟨.polynomial 27, [21, 49, 6, 80, 13, 70, 56], ⟨157, true, (6071/40000)⟩⟩, ⟨.polynomial 31, [89, 48, 2], ⟨25, true, (355419/1000000)⟩⟩]
def state69 : List Endpoint := [⟨25, true, (355419/1000000)⟩, ⟨157, true, (6071/40000)⟩, ⟨279, true, (173849/1000000)⟩, ⟨256, true, (131673/1000000)⟩, ⟨69, true, (110419/1000000)⟩, ⟨167, true, (32531/250000)⟩, ⟨17, true, (10591/62500)⟩, ⟨678, true, (8347/62500)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨25, true, (355419/1000000)⟩, ⟨157, true, (6071/40000)⟩, ⟨279, true, (173849/1000000)⟩, ⟨256, true, (131673/1000000)⟩, ⟨69, true, (110419/1000000)⟩, ⟨167, true, (32531/250000)⟩, ⟨17, true, (10591/62500)⟩, ⟨678, true, (8347/62500)⟩, ⟨149, true, (134433/1000000)⟩, ⟨247, true, (74761/500000)⟩, ⟨349, true, (159623/500000)⟩, ⟨129, true, (82337/250000)⟩, ⟨235, true, (386797/1000000)⟩, ⟨48, true, (428239/1000000)⟩, ⟨37, true, (34489/100000)⟩, ⟨124, true, (88501/125000)⟩, ⟨58, true, (706287/1000000)⟩, ⟨35, true, (706287/1000000)⟩, ⟨347, true, (66623/500000)⟩, ⟨57, true, (70079/500000)⟩, ⟨267, true, (54079/500000)⟩, ⟨567, true, (106437/1000000)⟩, ⟨179, true, (29151/200000)⟩, ⟨237, true, (200797/1000000)⟩, ⟨56, true, (65373/500000)⟩, ⟨359, true, (150711/500000)⟩, ⟨37, false, (631727/1000000)⟩, ⟨349, false, (38174251249/50000000000)⟩, ⟨129, false, (280977853/500000000)⟩, ⟨124, false, (86447/100000)⟩, ⟨245, false, (2488135671/4000000000)⟩, ⟨58, false, (434953/500000)⟩, ⟨45, false, (5102922321/8000000000)⟩, ⟨35, false, (109173/125000)⟩, ⟨29, false, (2677584643/5000000000)⟩, ⟨27, false, (533981168641/1000000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4409/8000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (17228844607/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 14, 15, 19, 21, 22, 23, 24, 25, 26, 28, 29, 31, 35, 36, 49, 50, 52, 55, 56, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 36, [55, 6, 40], ⟨14, true, (5554/15625)⟩⟩, ⟨.polynomial 39, [54, 53, 8], ⟨78, true, (4993/15625)⟩⟩, ⟨.polynomial 42, [11, 4, 40], ⟨249, true, (416371/1000000)⟩⟩, ⟨.polynomial 46, [43, 42, 8], ⟨146, true, (79031/250000)⟩⟩, ⟨.polynomial 79, [25, 40, 11], ⟨568, true, (332989/1000000)⟩⟩, ⟨.polynomial 47, [4, 37], ⟨15, true, (6691/50000)⟩⟩, ⟨.polynomial 48, [18, 36], ⟨234, true, (30321/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [42, 27, 60, 65, 61, 18, 29], ⟨169, true, (143351/1000000)⟩⟩]
def state70 : List Endpoint := [⟨169, true, (143351/1000000)⟩, ⟨234, true, (30321/200000)⟩, ⟨15, true, (6691/50000)⟩, ⟨568, true, (332989/1000000)⟩, ⟨146, true, (79031/250000)⟩, ⟨249, true, (416371/1000000)⟩, ⟨78, true, (4993/15625)⟩, ⟨14, true, (5554/15625)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [42, 56, 12, 66, 25, 20, 33], ⟨356, true, (48667/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [43, 57, 13, 67, 23, 32, 51], ⟨367, true, (158971/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [43, 1, 34, 67, 23, 56, 51], ⟨468, true, (121221/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [37, 1, 64, 68, 5, 56, 12], ⟨156, true, (197897/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [43, 7, 64, 36, 71, 24, 63], ⟨236, true, (124409/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [44, 49, 11, 32, 72, 25, 64], ⟨237, true, (200923/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [42, 6, 62, 63, 29, 11], ⟨246, true, (186077/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [43, 7, 63, 64, 8, 62, 25], ⟨346, true, (245499/1000000)⟩⟩]
def state71 : List Endpoint := [⟨346, true, (245499/1000000)⟩, ⟨246, true, (186077/1000000)⟩, ⟨237, true, (200923/1000000)⟩, ⟨236, true, (124409/1000000)⟩, ⟨156, true, (197897/1000000)⟩, ⟨468, true, (121221/500000)⟩, ⟨367, true, (158971/1000000)⟩, ⟨356, true, (48667/125000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨346, true, (245499/1000000)⟩, ⟨246, true, (186077/1000000)⟩, ⟨237, true, (200923/1000000)⟩, ⟨236, true, (124409/1000000)⟩, ⟨156, true, (197897/1000000)⟩, ⟨468, true, (121221/500000)⟩, ⟨169, true, (143351/1000000)⟩, ⟨568, true, (332989/1000000)⟩, ⟨146, true, (79031/250000)⟩, ⟨14, true, (5554/15625)⟩, ⟨25, true, (355419/1000000)⟩, ⟨256, true, (131673/1000000)⟩, ⟨167, true, (32531/250000)⟩, ⟨149, true, (134433/1000000)⟩, ⟨58, true, (706287/1000000)⟩, ⟨347, true, (66623/500000)⟩, ⟨567, true, (106437/1000000)⟩, ⟨359, true, (150711/500000)⟩, ⟨349, false, (38174251249/50000000000)⟩, ⟨129, false, (280977853/500000000)⟩, ⟨124, false, (86447/100000)⟩, ⟨245, false, (2488135671/4000000000)⟩, ⟨45, false, (5102922321/8000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (17228844607/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 8, 11, 12, 15, 16, 19, 21, 24, 32, 34, 37, 41, 43, 44, 45, 46, 48, 52, 53, 54, 55, 56, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [19, 6, 33, 34, 20, 13], ⟨146, false, (278047/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [19, 26, 29, 16, 4, 2, 34], ⟨267, true, (108163/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [1, 14, 28, 29, 34, 2], ⟨347, true, (66629/500000)⟩⟩, ⟨.polynomial 53, [1, 29], ⟨124, true, (708013/1000000)⟩⟩, ⟨.polynomial 59, [44, 41, 9], ⟨48, true, (214221/500000)⟩⟩, ⟨.polynomial 62, [7, 40, 35], ⟨235, true, (386923/1000000)⟩⟩, ⟨.polynomial 63, [9, 40, 35], ⟨123, true, (310409/1000000)⟩⟩, ⟨.polynomial 64, [18, 41, 11], ⟨125, true, (42257/100000)⟩⟩]
def state72 : List Endpoint := [⟨125, true, (42257/100000)⟩, ⟨123, true, (310409/1000000)⟩, ⟨235, true, (386923/1000000)⟩, ⟨48, true, (214221/500000)⟩, ⟨124, true, (708013/1000000)⟩, ⟨347, true, (66629/500000)⟩, ⟨267, true, (108163/1000000)⟩, ⟨146, false, (278047/500000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 65, [42, 41, 14], ⟨129, true, (329351/1000000)⟩⟩, ⟨.polynomial 75, [25, 4, 32, 49, 16, 48, 31], ⟨678, true, (167/1250)⟩⟩, ⟨.polynomial 18, [19, 45, 37, 20, 49, 2, 31], ⟨17, true, (8473/50000)⟩⟩, ⟨.polynomial 19, [19, 46, 37, 3, 38, 22, 32], ⟨167, true, (8133/62500)⟩⟩, ⟨.polynomial 36, [51, 1, 39], ⟨14, true, (17773/50000)⟩⟩, ⟨.polynomial 39, [51, 50, 3], ⟨78, true, (799/2500)⟩⟩, ⟨.polynomial 46, [41, 40, 2], ⟨146, true, (9879/31250)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [33, 40, 43, 12, 8, 11, 6], ⟨127, true, (362147/1000000)⟩⟩]
def state73 : List Endpoint := [⟨127, true, (362147/1000000)⟩, ⟨146, true, (9879/31250)⟩, ⟨78, true, (799/2500)⟩, ⟨14, true, (17773/50000)⟩, ⟨167, true, (8133/62500)⟩, ⟨17, true, (8473/50000)⟩, ⟨678, true, (167/1250)⟩, ⟨129, true, (329351/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-214221/500000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-706287/1000000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-17773/50000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2]), (-1,[1]), ((-386923/1000000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-708013/1000000),[])]
def factor7 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-329351/1000000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-150711/500000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-799/2500),[])]
def factor17 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-362147/1000000),[])]
def factor18 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-9879/31250),[])]
def factor19 : Polynomial := [(1,[5]),(-1,[3])]
def factor20 : Polynomial := [(1,[2]),(-1,[4])]
def factor21 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[6]), (1,[1])]
def factor28 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (0,6,4,5) [7] false
end CoordinateRelation29
def factor29 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[7]), (1,[3, 6]), (-1,[0, 6])]
namespace CoordinateRelation30
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation30
def factor30 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state73, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (214221/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((214221/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (706287/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((706287/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (17773/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((17773/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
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
  · have he := hb (⟨235, true, (386923/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((386923/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (708013/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((708013/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (329351/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((329351/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (150711/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((150711/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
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
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (799/2500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((799/2500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (362147/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((362147/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (9879/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((9879/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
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
  · have he := p.projected_budgets.2.t2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,6,4,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation29.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation29.rel.index facts true).getD [] = (CoordinateRelation29.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.rel.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation30.terms (by simpa [CoordinateRelation30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.terms) hs (by decide +kernel) hr
    unfold factor30
    norm_num [CoordinateRelation30.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((1059/8000),(100879/200000)), ((21307/125000),(48531/100000)), ((112093/200000),(872141/1000000)), ((112093/200000),(859717/1000000)), ((112093/200000),(872141/1000000)), ((282419/500000),(859717/1000000)), ((21307/125000),(219413/500000)), ((112681/500000),(543661/1000000)), ((439559/1000000),(779217/1000000)), ((225981/500000),(766829/1000000)), ((48101/62500),1), ((1059/8000),(420573/1000000)), ((209197/1000000),(570811/1000000)), ((77583/100000),1)]

def box0 : Box := [((16419/125000),(50901/100000)), ((165363/1000000),(486461/1000000)), ((276143/500000),(109173/125000)), ((69817/125000),(86447/100000)), ((4409/8000),(109173/125000)), ((552689/1000000),(86447/100000)), ((165363/1000000),(443819/1000000)), ((222989/1000000),(34317/62500)), ((430499/1000000),(780893/1000000)), ((440187/1000000),(771797/1000000)), ((379419/500000),1), ((16419/125000),(13311/31250)), ((187191/1000000),(572771/1000000)), ((377447/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(16419/125000)⟩, ⟨1,3,true,(69817/125000)⟩, ⟨2,10,true,(379419/500000)⟩, ⟨2,11,false,(13311/31250)⟩, ⟨3,0,false,(50901/100000)⟩, ⟨4,11,true,(16419/125000)⟩, ⟨5,1,false,(486461/1000000)⟩, ⟨5,2,true,(276143/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((16419/125000),(50901/100000)), ((165363/1000000),(486461/1000000)), ((276143/500000),(174629/200000)), ((69817/125000),(86447/100000)), ((4409/8000),(109173/125000)), ((111961/200000),(86069/100000)), ((165363/1000000),(443819/1000000)), ((7011/31250),(34317/62500)), ((430499/1000000),(780893/1000000)), ((440187/1000000),(385321/500000)), ((379419/500000),1), ((16419/125000),(13311/31250)), ((205809/1000000),(285981/500000)), ((770017/1000000),1)]
def cutGroup1 : List Cut := [⟨6,5,true,(111961/200000)⟩, ⟨7,12,true,(205809/1000000)⟩, ⟨8,2,false,(174629/200000)⟩, ⟨9,12,false,(285981/500000)⟩, ⟨10,5,false,(86069/100000)⟩, ⟨10,13,true,(770017/1000000)⟩, ⟨11,9,false,(385321/500000)⟩, ⟨12,7,true,(7011/31250)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((16419/125000),(50901/100000)), ((165363/1000000),(486461/1000000)), ((276143/500000),(174629/200000)), ((69817/125000),(86069/100000)), ((4409/8000),(174629/200000)), ((111961/200000),(86069/100000)), ((167923/1000000),(55051/125000)), ((7011/31250),(546227/1000000)), ((27379/62500),(78033/100000)), ((56369/125000),(385321/500000)), ((379419/500000),1), ((16419/125000),(13311/31250)), ((205809/1000000),(285981/500000)), ((770017/1000000),1)]
def cutGroup2 : List Cut := [⟨13,6,true,(167923/1000000)⟩, ⟨14,6,false,(55051/125000)⟩, ⟨15,8,false,(78033/100000)⟩, ⟨16,9,true,(56369/125000)⟩, ⟨17,8,true,(27379/62500)⟩, ⟨18,7,false,(546227/1000000)⟩, ⟨19,3,false,(86069/100000)⟩, ⟨20,4,false,(174629/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((32849/250000),(50901/100000)), ((167923/1000000),(486461/1000000)), ((276143/500000),(5453/6250)), ((69817/125000),(860501/1000000)), ((69817/125000),(5453/6250)), ((111961/200000),(860501/1000000)), ((167923/1000000),(55051/125000)), ((7011/31250),(546227/1000000)), ((27379/62500),(78033/100000)), ((56369/125000),(385321/500000)), ((379419/500000),1), ((32849/250000),(13311/31250)), ((205809/1000000),(285981/500000)), ((770017/1000000),1)]
def cutGroup3 : List Cut := [⟨21,0,true,(32849/250000)⟩, ⟨22,11,true,(32849/250000)⟩, ⟨23,2,false,(5453/6250)⟩, ⟨24,4,false,(5453/6250)⟩, ⟨25,3,false,(860501/1000000)⟩, ⟨26,5,false,(860501/1000000)⟩, ⟨27,1,true,(167923/1000000)⟩, ⟨28,4,true,(69817/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((131997/1000000),(505041/1000000)), ((167923/1000000),(486461/1000000)), ((69817/125000),(5453/6250)), ((279919/500000),(860501/1000000)), ((69817/125000),(5453/6250)), ((111961/200000),(860501/1000000)), ((167923/1000000),(55051/125000)), ((7011/31250),(10903/20000)), ((27379/62500),(78033/100000)), ((56369/125000),(385321/500000)), ((383741/500000),1), ((131997/1000000),(421533/1000000)), ((205809/1000000),(285981/500000)), ((770017/1000000),1)]
def cutGroup4 : List Cut := [⟨29,7,false,(10903/20000)⟩, ⟨30,2,true,(69817/125000)⟩, ⟨0,0,true,(131997/1000000)⟩, ⟨1,3,true,(279919/500000)⟩, ⟨2,10,true,(383741/500000)⟩, ⟨2,11,false,(421533/1000000)⟩, ⟨3,0,false,(505041/1000000)⟩, ⟨4,11,true,(131997/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((131997/1000000),(505041/1000000)), ((167923/1000000),(485557/1000000)), ((69817/125000),(436171/500000)), ((279919/500000),(860501/1000000)), ((69817/125000),(5453/6250)), ((564087/1000000),(859907/1000000)), ((167923/1000000),(55051/125000)), ((7011/31250),(10903/20000)), ((27379/62500),(78033/100000)), ((56369/125000),(767371/1000000)), ((383741/500000),1), ((131997/1000000),(421533/1000000)), ((104319/500000),(285529/500000)), ((19373/25000),1)]
def cutGroup5 : List Cut := [⟨5,1,false,(485557/1000000)⟩, ⟨6,5,true,(564087/1000000)⟩, ⟨7,12,true,(104319/500000)⟩, ⟨8,2,false,(436171/500000)⟩, ⟨9,12,false,(285529/500000)⟩, ⟨10,5,false,(859907/1000000)⟩, ⟨10,13,true,(19373/25000)⟩, ⟨11,9,false,(767371/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((131997/1000000),(505041/1000000)), ((167923/1000000),(485557/1000000)), ((69817/125000),(436171/500000)), ((279919/500000),(859907/1000000)), ((69817/125000),(5453/6250)), ((564087/1000000),(859907/1000000)), ((169617/1000000),(6862/15625)), ((224997/1000000),(13601/25000)), ((439217/1000000),(97431/125000)), ((451597/1000000),(767371/1000000)), ((383741/500000),1), ((131997/1000000),(421533/1000000)), ((104319/500000),(285529/500000)), ((19373/25000),1)]
def cutGroup6 : List Cut := [⟨12,7,true,(224997/1000000)⟩, ⟨13,6,true,(169617/1000000)⟩, ⟨14,6,false,(6862/15625)⟩, ⟨15,8,false,(97431/125000)⟩, ⟨16,9,true,(451597/1000000)⟩, ⟨17,8,true,(439217/1000000)⟩, ⟨18,7,false,(13601/25000)⟩, ⟨19,3,false,(859907/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((132023/1000000),(505041/1000000)), ((169617/1000000),(485557/1000000)), ((69817/125000),(872233/1000000)), ((279919/500000),(171971/200000)), ((69817/125000),(872233/1000000)), ((564087/1000000),(171971/200000)), ((169617/1000000),(6862/15625)), ((224997/1000000),(13601/25000)), ((439217/1000000),(97431/125000)), ((451597/1000000),(767371/1000000)), ((383741/500000),1), ((132023/1000000),(421533/1000000)), ((104319/500000),(285529/500000)), ((19373/25000),1)]
def cutGroup7 : List Cut := [⟨20,4,false,(436171/500000)⟩, ⟨21,0,true,(132023/1000000)⟩, ⟨22,11,true,(132023/1000000)⟩, ⟨23,2,false,(872233/1000000)⟩, ⟨24,4,false,(872233/1000000)⟩, ⟨25,3,false,(171971/200000)⟩, ⟨26,5,false,(171971/200000)⟩, ⟨27,1,true,(169617/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((66181/500000),(100879/200000)), ((169617/1000000),(485557/1000000)), ((279919/500000),(872233/1000000)), ((112093/200000),(171971/200000)), ((279919/500000),(872233/1000000)), ((564087/1000000),(171971/200000)), ((169617/1000000),(6862/15625)), ((224997/1000000),(13601/25000)), ((439217/1000000),(97431/125000)), ((451597/1000000),(767371/1000000)), ((48101/62500),1), ((66181/500000),(420573/1000000)), ((104319/500000),(285529/500000)), ((19373/25000),1)]
def cutGroup8 : List Cut := [⟨28,4,true,(279919/500000)⟩, ⟨30,2,true,(279919/500000)⟩, ⟨0,0,true,(66181/500000)⟩, ⟨1,3,true,(112093/200000)⟩, ⟨2,10,true,(48101/62500)⟩, ⟨2,11,false,(420573/1000000)⟩, ⟨3,0,false,(100879/200000)⟩, ⟨4,11,true,(66181/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((66181/500000),(100879/200000)), ((169617/1000000),(48531/100000)), ((279919/500000),(218041/250000)), ((112093/200000),(171971/200000)), ((279919/500000),(872233/1000000)), ((282419/500000),(859737/1000000)), ((169617/1000000),(6862/15625)), ((224997/1000000),(13601/25000)), ((439217/1000000),(97431/125000)), ((451597/1000000),(766829/1000000)), ((48101/62500),1), ((66181/500000),(420573/1000000)), ((209197/1000000),(570811/1000000)), ((77583/100000),1)]
def cutGroup9 : List Cut := [⟨5,1,false,(48531/100000)⟩, ⟨6,5,true,(282419/500000)⟩, ⟨7,12,true,(209197/1000000)⟩, ⟨8,2,false,(218041/250000)⟩, ⟨9,12,false,(570811/1000000)⟩, ⟨10,5,false,(859737/1000000)⟩, ⟨10,13,true,(77583/100000)⟩, ⟨11,9,false,(766829/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((66181/500000),(100879/200000)), ((169617/1000000),(48531/100000)), ((279919/500000),(218041/250000)), ((112093/200000),(859737/1000000)), ((279919/500000),(872233/1000000)), ((282419/500000),(859737/1000000)), ((21307/125000),(219413/500000)), ((112681/500000),(543661/1000000)), ((439559/1000000),(779217/1000000)), ((225981/500000),(766829/1000000)), ((48101/62500),1), ((66181/500000),(420573/1000000)), ((209197/1000000),(570811/1000000)), ((77583/100000),1)]
def cutGroup10 : List Cut := [⟨12,7,true,(112681/500000)⟩, ⟨13,6,true,(21307/125000)⟩, ⟨14,6,false,(219413/500000)⟩, ⟨15,8,false,(779217/1000000)⟩, ⟨16,9,true,(225981/500000)⟩, ⟨17,8,true,(439559/1000000)⟩, ⟨18,7,false,(543661/1000000)⟩, ⟨19,3,false,(859737/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((1059/8000),(100879/200000)), ((21307/125000),(48531/100000)), ((279919/500000),(872141/1000000)), ((112093/200000),(859717/1000000)), ((279919/500000),(872141/1000000)), ((282419/500000),(859717/1000000)), ((21307/125000),(219413/500000)), ((112681/500000),(543661/1000000)), ((439559/1000000),(779217/1000000)), ((225981/500000),(766829/1000000)), ((48101/62500),1), ((1059/8000),(420573/1000000)), ((209197/1000000),(570811/1000000)), ((77583/100000),1)]
def cutGroup11 : List Cut := [⟨20,4,false,(218041/250000)⟩, ⟨21,0,true,(1059/8000)⟩, ⟨22,11,true,(1059/8000)⟩, ⟨23,2,false,(872141/1000000)⟩, ⟨24,4,false,(872141/1000000)⟩, ⟨25,3,false,(859717/1000000)⟩, ⟨26,5,false,(859717/1000000)⟩, ⟨27,1,true,(21307/125000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨28,4,true,(112093/200000)⟩, ⟨30,2,true,(112093/200000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state73, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hHQR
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
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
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
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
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
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  exact coordinate_bounds p hbox hs hstate73


end Stage1

theorem bounds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmmm.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hHQR
  exact Stage1.phaseOne_box p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.BoundsRppmmmppm
