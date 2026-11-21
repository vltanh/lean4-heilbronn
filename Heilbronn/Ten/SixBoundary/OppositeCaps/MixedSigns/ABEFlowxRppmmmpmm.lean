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

/-! The scalar contradiction of the AB/EF route Rppmmmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rppmmmpmm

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

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,0) true, Bracket.fact (5,6,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,9) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,2,8) true, Bracket.fact (3,6,9) false, Bracket.fact (7,0,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) false, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) false :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb14 := (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,8) true) :: tb6
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 5, .central true, .hull 4, false, true⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 4, false, true⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩]) ht6 (by rfl)
  let tb18 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,6,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,9) true) :: tb14
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht14 (by rfl)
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
  have hf21 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb22 := (Bracket.fact (9,2,7) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨458, false, (233153525199/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (436601/500000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨128, false, (6482637257/7812500000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (23329/31250)⟩, ⟨235, false, (23329/31250)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨89, false, (109437/125000)⟩, ⟨58, false, (109437/125000)⟩, ⟨49, false, (650311691/781250000)⟩, ⟨48, false, (374349/500000)⟩, ⟨14, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨13, false, (20490741213/31250000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨34, false, (5208095073/6250000000)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (1609444381/3906250000)⟩, ⟨689, true, (279/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (63399/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨349, true, (74547939641/343750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (8247685593/62500000000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨345, true, (7763/62500)⟩, ⟨289, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (28738987469/100000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (4,1,9) false (29078952967/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((29078952967/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (233153525199/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((233153525199/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (2,3,9) true (23329/31250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((23329/31250))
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
    cap_seed hs (0,8,9) true (109437/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((109437/125000))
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
    cap_seed hs (0,4,9) true (650311691/781250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((650311691/781250000))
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
    cap_seed hs (0,3,4) true (5208095073/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((5208095073/6250000000))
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
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,3) true (1609444381/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((1609444381/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (63399/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-63399/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (27525805199/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-27525805199/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (74547939641/343750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-74547939641/343750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (2,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,6,8,9⟩
def clause : Clause := [[(-1,[46, 89]), (1,[48, 69]), (-1,[49, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,7,9⟩
def clause : Clause := [[(-1,[35, 379]), (-1,[37, 359]), (1,[39, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨6,0,4,8,9⟩
def clause : Clause := [[(-1,[46, 689]), (-1,[68, 469]), (1,[69, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 8 3 5 7 9
def clause : Clause := [[(1,[357, 89]), (-1,[579, 38]), (-1,[379, 58]), (-1,[359, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 9 3 1 6 8
def clause : Clause := [[(-1,[136, 89]), (1,[168, 39]), (-1,[368, 19]), (-1,[138, 69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 5 0 3 7 9
def clause : Clause := [[(-1,[37, 259]), (-1,[379, 25]), (1,[79, 235]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 6 0 3 8 9
def clause : Clause := [[(-1,[38, 269]), (-1,[389, 26]), (-1,[89, 236]), (1,[39, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 9 0 3 6 7
def clause : Clause := [[(-1,[36, 279]), (1,[367, 29]), (-1,[67, 239]), (-1,[37, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 9 0 6 7 8
def clause : Clause := [[(-1,[67, 289]), (1,[678, 29]), (-1,[78, 269]), (-1,[68, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 9 0 2 4 7
def clause : Clause := [[(-1,[24, 379]), (1,[247, 39]), (-1,[47, 239]), (-1,[27, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (1,[57, 239]), (-1,[27, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 9 0 2 7 8
def clause : Clause := [[(-1,[27, 389]), (1,[278, 39]), (-1,[78, 239]), (-1,[28, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 9 0 5 7 8
def clause : Clause := [[(-1,[57, 389]), (1,[578, 39]), (-1,[78, 359]), (-1,[58, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 9 0 5 7 8
def clause : Clause := [[(-1,[57, 189]), (-1,[578, 19]), (-1,[78, 159]), (1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(1,[35, 679]), (-1,[359, 67]), (-1,[59, 367]), (-1,[39, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(1,[35, 789]), (-1,[358, 79]), (-1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (-1,[379]), (1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (2,7,5,9,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,9,0)]), (-1,[(9,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,0)]), (-1,[(9,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨0,3,6,7,9⟩
def clause : Clause := [[(-1,[36, 79]), (1,[37, 69]), (-1,[39, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(1,[36, 89]), (-1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨9,0,2,3,8⟩
def clause : Clause := [[(-1,[29, 389]), (1,[39, 289]), (-1,[89, 239])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨9,0,3,7,8⟩
def clause : Clause := [[(1,[39, 789]), (-1,[79, 389]), (-1,[89, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(1,[256, 39]), (-1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 0 4 2 5 7 8
def clause : Clause := [[(-1,[257, 48]), (-1,[578, 24]), (1,[278, 45]), (-1,[258, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 2 7 0 5 8 9
def clause : Clause := [[(1,[58, 279]), (-1,[589, 27]), (-1,[89, 257]), (-1,[59, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(-1,[46, 289]), (1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 7 8 0 2 3 9
def clause : Clause := [[(-1,[23, 789]), (-1,[239, 78]), (1,[39, 278]), (-1,[29, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 7 9 0 3 4 5
def clause : Clause := [[(-1,[34, 579]), (-1,[345, 79]), (-1,[45, 379]), (1,[35, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C92

namespace C93
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C93

namespace C94
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (3,6,9) 7
def clause : Clause := [[(1,[369]), (-1,[367]), (-1,[679]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [[(-1,[35, 67]), (-1,[36, 57]), (1,[37, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 0 9 3 1 7 8
def clause : Clause := [[(1,[137, 89]), (-1,[178, 39]), (-1,[378, 19]), (-1,[138, 79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 2 9 0 1 6 7
def clause : Clause := [[(-1,[16, 279]), (1,[167, 29]), (-1,[67, 129]), (-1,[17, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 3 6 0 4 8 9
def clause : Clause := [[(-1,[48, 369]), (-1,[489, 36]), (1,[89, 346]), (-1,[49, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 3 9 0 5 6 7
def clause : Clause := [[(-1,[56, 379]), (-1,[567, 39]), (-1,[67, 359]), (1,[57, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [[(-1,[45, 789]), (-1,[458, 79]), (1,[58, 479]), (-1,[48, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(-1,[37, 579]), (-1,[57, 379]), (1,[79, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨8,0,3,4,9⟩
def clause : Clause := [[(-1,[38, 489]), (1,[48, 389]), (-1,[89, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 0 8 2 5 7 9
def clause : Clause := [[(-1,[257, 89]), (-1,[579, 28]), (1,[279, 58]), (-1,[259, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.supportPent (9,6,2,7,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C107

namespace C108
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [[(1,[56, 78]), (-1,[57, 68]), (-1,[58, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨9,4,5,1,6⟩
def clause : Clause := [[(-1,[459, 169]), (1,[149, 569]), (-1,[469, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 0 7 3 1 6 8
def clause : Clause := [[(-1,[136, 78]), (1,[168, 37]), (-1,[368, 17]), (-1,[138, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(1,[256, 89]), (-1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨5,0,2,7,9⟩
def clause : Clause := [[(-1,[25, 579]), (1,[57, 259]), (-1,[59, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(1,[37, 789]), (-1,[78, 379]), (-1,[79, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨0,6,7,8,9⟩
def clause : Clause := [[(-1,[67, 89]), (-1,[68, 79]), (1,[69, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [[(1,[56, 678]), (-1,[67, 568]), (-1,[68, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 3 4 0 5 8 9
def clause : Clause := [[(1,[58, 349]), (-1,[589, 34]), (-1,[89, 345]), (-1,[59, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C134

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,5,9,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C59.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C60.terms (by
      have hS := p.triangle_spread (i := 2) (j := 6) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 9) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 9) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 9) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C61.terms (by
      have hS := p.triangle_spread (i := 3) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C62.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 9) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,6,2,7,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    signed_clause hs C134.terms (by
      have h := p.upper_area.1
      norm_num [C134.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [25, 94, 59], ⟨69, false, (73487/200000)⟩⟩, ⟨.polynomial 1, [90, 85, 56], ⟨34, true, (158981/500000)⟩⟩, ⟨.polynomial 2, [99, 75, 94, 89, 23], ⟨28, true, (13491/125000)⟩⟩, ⟨.polynomial 3, [94, 80, 93, 82, 24], ⟨15, true, (13491/125000)⟩⟩, ⟨.polynomial 4, [88, 77, 85, 79, 22], ⟨69, true, (120861/1000000)⟩⟩, ⟨.polynomial 5, [76, 71, 74, 72, 11], ⟨234, true, (27263/250000)⟩⟩, ⟨.polynomial 6, [103, 57, 97, 75, 19], ⟨38, true, (98041/1000000)⟩⟩, ⟨.polynomial 7, [0, 60, 93, 61, 31], ⟨389, true, (102969/1000000)⟩⟩]
def state0 : List Endpoint := [⟨389, true, (102969/1000000)⟩, ⟨38, true, (98041/1000000)⟩, ⟨234, true, (27263/250000)⟩, ⟨69, true, (120861/1000000)⟩, ⟨15, true, (13491/125000)⟩, ⟨28, true, (13491/125000)⟩, ⟨34, true, (158981/500000)⟩, ⟨69, false, (73487/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [99, 54, 96, 58, 29], ⟨357, true, (13491/125000)⟩⟩, ⟨.polynomial 9, [80, 63, 78, 65, 23], ⟨138, true, (51297/500000)⟩⟩, ⟨.polynomial 10, [4, 48, 77, 64, 14], ⟨248, true, (108757/1000000)⟩⟩, ⟨.polynomial 11, [102, 52, 90, 68, 31], ⟨359, true, (2757/25000)⟩⟩, ⟨.polynomial 12, [92, 53, 91, 54, 32], ⟨589, true, (106073/1000000)⟩⟩, ⟨.polynomial 13, [80, 47, 74, 58, 21], ⟨149, true, (30043/250000)⟩⟩, ⟨.polynomial 14, [98, 42, 89, 50, 13], ⟨468, true, (141233/1000000)⟩⟩, ⟨.polynomial 15, [8, 57, 95, 69, 33], ⟨358, true, (98383/1000000)⟩⟩]
def state1 : List Endpoint := [⟨358, true, (98383/1000000)⟩, ⟨468, true, (141233/1000000)⟩, ⟨149, true, (30043/250000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨359, true, (2757/25000)⟩, ⟨248, true, (108757/1000000)⟩, ⟨138, true, (51297/500000)⟩, ⟨357, true, (13491/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [98, 3, 89, 58, 32], ⟨489, true, (107523/1000000)⟩⟩, ⟨.polynomial 17, [103, 51, 94, 5, 20], ⟨59, true, (54201/500000)⟩⟩, ⟨.polynomial 18, [83, 52, 79, 59, 19], ⟨259, true, (12269/125000)⟩⟩, ⟨.polynomial 19, [91, 102, 10, 115, 82, 17, 39], ⟨237, true, (1241/10000)⟩⟩, ⟨.polynomial 20, [82, 101, 79, 105, 81, 104, 46], ⟨169, true, (112813/1000000)⟩⟩, ⟨.polynomial 21, [53, 14, 67, 101, 9, 95, 36], ⟨357, true, (59639/500000)⟩⟩, ⟨.polynomial 22, [71, 95, 70, 99, 12, 17, 43], ⟨168, true, (51043/500000)⟩⟩, ⟨.polynomial 23, [111, 4, 69, 118, 109, 86, 36], ⟨79, true, (31579/200000)⟩⟩]
def state2 : List Endpoint := [⟨79, true, (31579/200000)⟩, ⟨168, true, (51043/500000)⟩, ⟨357, true, (59639/500000)⟩, ⟨169, true, (112813/1000000)⟩, ⟨237, true, (1241/10000)⟩, ⟨259, true, (12269/125000)⟩, ⟨59, true, (54201/500000)⟩, ⟨489, true, (107523/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [109, 87, 63, 119, 107, 88, 35], ⟨17, true, (113943/1000000)⟩⟩, ⟨.polynomial 25, [116, 84, 13, 119, 7, 95, 46], ⟨256, true, (50619/500000)⟩⟩, ⟨.polynomial 26, [19, 85, 18, 120, 99, 96, 47], ⟨268, true, (99277/1000000)⟩⟩, ⟨.polynomial 27, [15, 120, 9, 7, 113, 90, 50], ⟨279, true, (124187/1000000)⟩⟩, ⟨.polynomial 28, [117, 0, 104, 96, 116, 87, 53], ⟨367, true, (22927/200000)⟩⟩, ⟨.polynomial 29, [105, 87, 103, 88, 104, 1, 54], ⟨678, true, (22927/200000)⟩⟩, ⟨.polynomial 30, [126, 76, 113, 98, 123, 83, 51], ⟨247, true, (67031/500000)⟩⟩, ⟨.polynomial 31, [126, 77, 94, 117, 124, 19, 43], ⟨57, true, (40607/250000)⟩⟩]
def state3 : List Endpoint := [⟨57, true, (40607/250000)⟩, ⟨247, true, (67031/500000)⟩, ⟨678, true, (22927/200000)⟩, ⟨367, true, (22927/200000)⟩, ⟨279, true, (124187/1000000)⟩, ⟨268, true, (99277/1000000)⟩, ⟨256, true, (50619/500000)⟩, ⟨17, true, (113943/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [125, 24, 106, 100, 29, 78, 53], ⟨278, true, (139079/1000000)⟩⟩, ⟨.polynomial 33, [1, 25, 107, 21, 113, 79, 54], ⟨578, true, (133627/1000000)⟩⟩, ⟨.polynomial 34, [101, 66, 20, 97, 95, 77, 43], ⟨157, true, (14689/125000)⟩⟩, ⟨.polynomial 35, [3, 64, 1, 112, 109, 69, 51], ⟨179, true, (95593/1000000)⟩⟩, ⟨.polynomial 36, [24, 112, 18, 7, 122, 69, 59], ⟨679, true, (19919/200000)⟩⟩, ⟨.polynomial 37, [21, 13, 117, 83, 30, 69, 60], ⟨789, true, (101843/1000000)⟩⟩, ⟨.polynomial 38, [132, 33, 97], ⟨29, true, (306861/1000000)⟩⟩, ⟨.polynomial 39, [128, 115, 10], ⟨37, true, (60127/200000)⟩⟩]
def state4 : List Endpoint := [⟨37, true, (60127/200000)⟩, ⟨29, true, (306861/1000000)⟩, ⟨789, true, (101843/1000000)⟩, ⟨679, true, (19919/200000)⟩, ⟨179, true, (95593/1000000)⟩, ⟨157, true, (14689/125000)⟩, ⟨578, true, (133627/1000000)⟩, ⟨278, true, (139079/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨37, true, (60127/200000)⟩, ⟨29, true, (306861/1000000)⟩, ⟨789, true, (101843/1000000)⟩, ⟨679, true, (19919/200000)⟩, ⟨179, true, (95593/1000000)⟩, ⟨157, true, (14689/125000)⟩, ⟨578, true, (133627/1000000)⟩, ⟨278, true, (139079/1000000)⟩, ⟨57, true, (40607/250000)⟩, ⟨247, true, (67031/500000)⟩, ⟨678, true, (22927/200000)⟩, ⟨367, true, (22927/200000)⟩, ⟨279, true, (124187/1000000)⟩, ⟨268, true, (99277/1000000)⟩, ⟨256, true, (50619/500000)⟩, ⟨17, true, (113943/1000000)⟩, ⟨79, true, (31579/200000)⟩, ⟨168, true, (51043/500000)⟩, ⟨357, true, (59639/500000)⟩, ⟨169, true, (112813/1000000)⟩, ⟨237, true, (1241/10000)⟩, ⟨59, true, (54201/500000)⟩, ⟨489, true, (107523/1000000)⟩, ⟨358, true, (98383/1000000)⟩, ⟨468, true, (141233/1000000)⟩, ⟨149, true, (30043/250000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨248, true, (108757/1000000)⟩, ⟨138, true, (51297/500000)⟩, ⟨389, true, (102969/1000000)⟩, ⟨38, true, (98041/1000000)⟩, ⟨69, true, (120861/1000000)⟩, ⟨15, true, (13491/125000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨458, false, (233153525199/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (23329/31250)⟩, ⟨235, false, (23329/31250)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨89, false, (109437/125000)⟩, ⟨58, false, (109437/125000)⟩, ⟨49, false, (650311691/781250000)⟩, ⟨48, false, (374349/500000)⟩, ⟨14, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨13, false, (20490741213/31250000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨34, false, (5208095073/6250000000)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (1609444381/3906250000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (63399/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨349, true, (74547939641/343750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨345, true, (7763/62500)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 32, 33, 35, 36, 40, 41, 42, 43, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 70, 71, 72, 74, 75, 77, 79, 80, 81, 82, 84, 85, 86, 87, 89, 92, 93, 94, 96, 97, 99, 100, 102, 103, 107, 109, 113, 115, 116, 117, 118, 120, 123, 124, 126, 129, 130, 133, 134, 137] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [52, 16, 71], ⟨37, false, (1836/3125)⟩⟩, ⟨.polynomial 41, [92, 16, 66], ⟨14, true, (299943/1000000)⟩⟩, ⟨.polynomial 42, [94, 88, 26], ⟨48, true, (327233/1000000)⟩⟩, ⟨.polynomial 43, [11, 50, 9], ⟨78, false, (579441/1000000)⟩⟩, ⟨.polynomial 44, [91, 90, 14], ⟨78, true, (60127/200000)⟩⟩, ⟨.polynomial 45, [25, 87, 23], ⟨235, true, (168189/500000)⟩⟩, ⟨.polynomial 46, [26, 18, 77], ⟨239, true, (341287/1000000)⟩⟩, ⟨.polynomial 47, [16, 19, 70], ⟨249, true, (351249/1000000)⟩⟩]
def state5 : List Endpoint := [⟨249, true, (351249/1000000)⟩, ⟨239, true, (341287/1000000)⟩, ⟨235, true, (168189/500000)⟩, ⟨78, true, (60127/200000)⟩, ⟨78, false, (579441/1000000)⟩, ⟨48, true, (327233/1000000)⟩, ⟨14, true, (299943/1000000)⟩, ⟨37, false, (1836/3125)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [90, 15, 14], ⟨258, true, (182853/500000)⟩⟩, ⟨.polynomial 49, [90, 22, 26], ⟨128, true, (294363/1000000)⟩⟩, ⟨.polynomial 50, [91, 89, 29], ⟨129, true, (298813/1000000)⟩⟩, ⟨.polynomial 51, [18, 23, 13], ⟨289, true, (365109/1000000)⟩⟩, ⟨.polynomial 52, [23, 83, 15], ⟨369, true, (30723/100000)⟩⟩, ⟨.polynomial 53, [72, 17, 15], ⟨189, true, (72609/250000)⟩⟩, ⟨.polynomial 54, [24, 17, 16], ⟨689, true, (316073/1000000)⟩⟩, ⟨.polynomial 55, [111, 11], ⟨28, true, (12097/100000)⟩⟩]
def state6 : List Endpoint := [⟨28, true, (12097/100000)⟩, ⟨689, true, (316073/1000000)⟩, ⟨189, true, (72609/250000)⟩, ⟨369, true, (30723/100000)⟩, ⟨289, true, (365109/1000000)⟩, ⟨129, true, (298813/1000000)⟩, ⟨128, true, (294363/1000000)⟩, ⟨258, true, (182853/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [112, 72], ⟨279, true, (128063/1000000)⟩⟩, ⟨.polynomial 57, [11, 59], ⟨234, true, (21899/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [74, 97, 49, 115, 26, 100, 79], ⟨567, true, (52333/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [73, 37, 27, 19, 112, 40], ⟨79, true, (165923/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [73, 93, 109, 114, 15, 92, 79], ⟨678, true, (122449/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,9, true⟩, [20, 32, 108, 115, 114, 1], ⟨69, true, (136119/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [21, 33, 109, 116, 54, 96, 27], ⟨156, true, (81037/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [75, 10, 1, 117, 20, 99, 45], ⟨468, true, (180443/1000000)⟩⟩]
def state7 : List Endpoint := [⟨468, true, (180443/1000000)⟩, ⟨156, true, (81037/500000)⟩, ⟨69, true, (136119/1000000)⟩, ⟨678, true, (122449/1000000)⟩, ⟨79, true, (165923/1000000)⟩, ⟨567, true, (52333/500000)⟩, ⟨234, true, (21899/200000)⟩, ⟨279, true, (128063/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [76, 95, 4, 24, 114, 47, 50], ⟨578, true, (20901/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [75, 90, 40, 116, 46, 92, 87], ⟨579, true, (94913/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,9, true⟩, [75, 2, 112, 118, 78, 101, 55], ⟨369, false, (295199/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,5, true⟩, [76, 3, 113, 119, 78, 62], ⟨456, false, (288253/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [75, 3, 23, 36, 75], ⟨78, false, (27293/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [76, 4, 24, 37, 50, 114], ⟨79, true, (165979/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,8, false⟩, [77, 5, 25, 38, 14, 21], ⟨278, true, (74341/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [78, 6, 26, 39, 85, 54], ⟨357, false, (4929/12500)⟩⟩]
def state8 : List Endpoint := [⟨357, false, (4929/12500)⟩, ⟨278, true, (74341/500000)⟩, ⟨79, true, (165979/1000000)⟩, ⟨78, false, (27293/50000)⟩, ⟨456, false, (288253/500000)⟩, ⟨369, false, (295199/500000)⟩, ⟨579, true, (94913/1000000)⟩, ⟨578, true, (20901/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [79, 7, 27, 40, 120, 94, 18], ⟨179, true, (129629/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [4, 12, 119, 120, 41, 123], ⟨56, true, (18239/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, true⟩, [5, 13, 120, 121, 4, 119], ⟨69, true, (146517/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [6, 14, 121, 122, 89, 3, 58], ⟨356, false, (627789/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,9, false⟩, [7, 15, 122, 123, 57, 10, 62], ⟨569, true, (312/3125)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [8, 16, 123, 124, 125, 4, 23], ⟨169, true, (66439/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [84, 23, 3, 124, 136, 122, 31], ⟨236, true, (59687/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [85, 41, 9, 34, 137, 123, 32], ⟨237, true, (89129/500000)⟩⟩]
def state9 : List Endpoint := [⟨237, true, (89129/500000)⟩, ⟨236, true, (59687/500000)⟩, ⟨169, true, (66439/500000)⟩, ⟨569, true, (312/3125)⟩, ⟨356, false, (627789/1000000)⟩, ⟨69, true, (146517/1000000)⟩, ⟨56, true, (18239/125000)⟩, ⟨179, true, (129629/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨237, true, (89129/500000)⟩, ⟨236, true, (59687/500000)⟩, ⟨169, true, (66439/500000)⟩, ⟨569, true, (312/3125)⟩, ⟨356, false, (627789/1000000)⟩, ⟨69, true, (146517/1000000)⟩, ⟨56, true, (18239/125000)⟩, ⟨278, true, (74341/500000)⟩, ⟨456, false, (288253/500000)⟩, ⟨369, false, (295199/500000)⟩, ⟨579, true, (94913/1000000)⟩, ⟨578, true, (20901/125000)⟩, ⟨468, true, (180443/1000000)⟩, ⟨156, true, (81037/500000)⟩, ⟨678, true, (122449/1000000)⟩, ⟨567, true, (52333/500000)⟩, ⟨234, true, (21899/200000)⟩, ⟨279, true, (128063/1000000)⟩, ⟨189, true, (72609/250000)⟩, ⟨369, true, (30723/100000)⟩, ⟨289, true, (365109/1000000)⟩, ⟨129, true, (298813/1000000)⟩, ⟨128, true, (294363/1000000)⟩, ⟨258, true, (182853/500000)⟩, ⟨249, true, (351249/1000000)⟩, ⟨14, true, (299943/1000000)⟩, ⟨29, true, (306861/1000000)⟩, ⟨789, true, (101843/1000000)⟩, ⟨57, true, (40607/250000)⟩, ⟨367, true, (22927/200000)⟩, ⟨256, true, (50619/500000)⟩, ⟨357, true, (59639/500000)⟩, ⟨59, true, (54201/500000)⟩, ⟨149, true, (30043/250000)⟩, ⟨248, true, (108757/1000000)⟩, ⟨138, true, (51297/500000)⟩, ⟨389, true, (102969/1000000)⟩, ⟨38, true, (98041/1000000)⟩, ⟨15, true, (13491/125000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (23329/31250)⟩, ⟨235, false, (23329/31250)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨89, false, (109437/125000)⟩, ⟨58, false, (109437/125000)⟩, ⟨49, false, (650311691/781250000)⟩, ⟨48, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨34, false, (5208095073/6250000000)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (1609444381/3906250000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (63399/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨349, true, (74547939641/343750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨345, true, (7763/62500)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 9, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 38, 41, 42, 48, 51, 54, 58, 61, 65, 67, 68, 69, 70, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 131, 132, 134, 135, 136, 137, 138] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [49, 31, 83, 0, 80, 19, 3], ⟨679, true, (121321/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,2, true⟩, [49, 74, 18, 1, 62, 60], ⟨27, false, (46023/100000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [45, 13, 9, 85, 28, 34, 88], ⟨79, true, (213533/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [46, 14, 10, 86, 24, 67, 21], ⟨179, true, (31261/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [46, 6, 84, 86, 88, 28], ⟨246, true, (34149/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,8, false⟩, [47, 7, 85, 87, 27, 25], ⟨268, true, (107727/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [48, 8, 86, 88, 22, 84, 82], ⟨346, true, (181043/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [49, 9, 87, 89, 92, 42, 43], ⟨368, true, (19239/200000)⟩⟩]
def state10 : List Endpoint := [⟨368, true, (19239/200000)⟩, ⟨346, true, (181043/1000000)⟩, ⟨268, true, (107727/1000000)⟩, ⟨246, true, (34149/200000)⟩, ⟨179, true, (31261/200000)⟩, ⟨79, true, (213533/1000000)⟩, ⟨27, false, (46023/100000)⟩, ⟨679, true, (121321/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [50, 10, 88, 90, 54, 41], ⟨146, false, (568289/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [18, 8, 82, 38, 88, 80, 78], ⟨457, true, (128711/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [18, 25, 76, 0, 35, 48, 100], ⟨17, true, (132979/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [19, 26, 77, 1, 45, 34, 5], ⟨278, true, (14953/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [3, 75, 78, 79, 89, 47, 4], ⟨378, true, (23773/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 3,6, true⟩, [52, 40, 9, 75, 87, 5, 32], ⟨367, true, (61299/500000)⟩⟩, ⟨.polynomial 58, [98, 56], ⟨249, true, (77567/200000)⟩⟩, ⟨.polynomial 59, [103, 30], ⟨35, true, (176129/250000)⟩⟩]
def state11 : List Endpoint := [⟨35, true, (176129/250000)⟩, ⟨249, true, (77567/200000)⟩, ⟨367, true, (61299/500000)⟩, ⟨378, true, (23773/250000)⟩, ⟨278, true, (14953/100000)⟩, ⟨17, true, (132979/1000000)⟩, ⟨457, true, (128711/1000000)⟩, ⟨146, false, (568289/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 60, [104, 15], ⟨39, true, (721171/1000000)⟩⟩, ⟨.polynomial 61, [105, 32], ⟨58, true, (176129/250000)⟩⟩, ⟨.polynomial 62, [106, 17], ⟨89, true, (721171/1000000)⟩⟩, ⟨.polynomial 63, [115, 111, 14], ⟨24, true, (71349/200000)⟩⟩, ⟨.polynomial 64, [116, 26, 50], ⟨25, true, (6803/20000)⟩⟩, ⟨.polynomial 0, [117, 26, 101], ⟨29, true, (332517/1000000)⟩⟩, ⟨.polynomial 1, [115, 114, 15], ⟨34, true, (367043/1000000)⟩⟩, ⟨.polynomial 65, [116, 111, 9], ⟨37, true, (154299/500000)⟩⟩]
def state12 : List Endpoint := [⟨37, true, (154299/500000)⟩, ⟨34, true, (367043/1000000)⟩, ⟨29, true, (332517/1000000)⟩, ⟨25, true, (6803/20000)⟩, ⟨24, true, (71349/200000)⟩, ⟨89, true, (721171/1000000)⟩, ⟨58, true, (176129/250000)⟩, ⟨39, true, (721171/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 66, [80, 21, 97], ⟨37, false, (265941/500000)⟩⟩, ⟨.polynomial 67, [116, 53, 15], ⟨45, true, (384139/1000000)⟩⟩, ⟨.polynomial 68, [117, 15, 93], ⟨14, true, (318979/1000000)⟩⟩, ⟨.polynomial 69, [119, 114, 39], ⟨48, true, (366443/1000000)⟩⟩, ⟨.polynomial 70, [119, 25, 93], ⟨49, true, (399533/1000000)⟩⟩, ⟨.polynomial 71, [117, 116, 43], ⟨78, true, (308449/1000000)⟩⟩, ⟨.polynomial 72, [31, 112, 104], ⟨123, true, (152687/500000)⟩⟩, ⟨.polynomial 73, [31, 48, 104], ⟨239, true, (399321/1000000)⟩⟩]
def state13 : List Endpoint := [⟨239, true, (399321/1000000)⟩, ⟨123, true, (152687/500000)⟩, ⟨78, true, (308449/1000000)⟩, ⟨49, true, (399533/1000000)⟩, ⟨48, true, (366443/1000000)⟩, ⟨14, true, (318979/1000000)⟩, ⟨45, true, (384139/1000000)⟩, ⟨37, false, (265941/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨239, true, (399321/1000000)⟩, ⟨123, true, (152687/500000)⟩, ⟨78, true, (308449/1000000)⟩, ⟨49, true, (399533/1000000)⟩, ⟨48, true, (366443/1000000)⟩, ⟨14, true, (318979/1000000)⟩, ⟨45, true, (384139/1000000)⟩, ⟨37, false, (265941/500000)⟩, ⟨37, true, (154299/500000)⟩, ⟨34, true, (367043/1000000)⟩, ⟨29, true, (332517/1000000)⟩, ⟨25, true, (6803/20000)⟩, ⟨24, true, (71349/200000)⟩, ⟨89, true, (721171/1000000)⟩, ⟨58, true, (176129/250000)⟩, ⟨39, true, (721171/1000000)⟩, ⟨35, true, (176129/250000)⟩, ⟨249, true, (77567/200000)⟩, ⟨378, true, (23773/250000)⟩, ⟨278, true, (14953/100000)⟩, ⟨457, true, (128711/1000000)⟩, ⟨146, false, (568289/1000000)⟩, ⟨179, true, (31261/200000)⟩, ⟨79, true, (213533/1000000)⟩, ⟨27, false, (46023/100000)⟩, ⟨679, true, (121321/1000000)⟩, ⟨237, true, (89129/500000)⟩, ⟨236, true, (59687/500000)⟩, ⟨169, true, (66439/500000)⟩, ⟨569, true, (312/3125)⟩, ⟨356, false, (627789/1000000)⟩, ⟨456, false, (288253/500000)⟩, ⟨579, true, (94913/1000000)⟩, ⟨578, true, (20901/125000)⟩, ⟨156, true, (81037/500000)⟩, ⟨567, true, (52333/500000)⟩, ⟨256, true, (50619/500000)⟩, ⟨59, true, (54201/500000)⟩, ⟨389, true, (102969/1000000)⟩, ⟨38, true, (98041/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (23329/31250)⟩, ⟨235, false, (23329/31250)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨89, false, (109437/125000)⟩, ⟨58, false, (109437/125000)⟩, ⟨49, false, (650311691/781250000)⟩, ⟨48, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨34, false, (5208095073/6250000000)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (1609444381/3906250000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (63399/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨349, true, (74547939641/343750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨345, true, (7763/62500)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 28, 29, 30, 31, 32, 33, 34, 35, 36, 40, 42, 43, 45, 47, 62, 64, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 74, [36, 80, 34], ⟨125, true, (44539/125000)⟩⟩, ⟨.polynomial 75, [82, 20, 34], ⟨258, true, (204869/500000)⟩⟩, ⟨.polynomial 76, [82, 80, 30], ⟨129, true, (159439/500000)⟩⟩, ⟨.polynomial 77, [23, 68, 38], ⟨456, true, (326377/1000000)⟩⟩, ⟨.polynomial 3, [20, 90, 95, 41, 61], ⟨15, true, (5711/50000)⟩⟩, ⟨.polynomial 78, [95, 28, 20, 90, 12], ⟨69, true, (163433/1000000)⟩⟩, ⟨.polynomial 79, [45, 0, 21, 90, 58], ⟨36, true, (23727/250000)⟩⟩, ⟨.polynomial 80, [101, 45, 22, 90, 56], ⟨38, true, (25667/250000)⟩⟩]
def state14 : List Endpoint := [⟨38, true, (25667/250000)⟩, ⟨36, true, (23727/250000)⟩, ⟨69, true, (163433/1000000)⟩, ⟨15, true, (5711/50000)⟩, ⟨456, true, (326377/1000000)⟩, ⟨129, true, (159439/500000)⟩, ⟨258, true, (204869/500000)⟩, ⟨125, true, (44539/125000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 7, [0, 82, 23, 83, 67], ⟨389, true, (21441/200000)⟩⟩, ⟨.polynomial 9, [10, 84, 92, 85, 60], ⟨138, true, (106357/1000000)⟩⟩, ⟨.polynomial 11, [26, 78, 47, 87, 66], ⟨359, true, (11447/100000)⟩⟩, ⟨.polynomial 12, [25, 79, 48, 80, 67], ⟨589, true, (109567/1000000)⟩⟩, ⟨.polynomial 13, [94, 76, 9, 82, 57], ⟨149, true, (63127/500000)⟩⟩, ⟨.polynomial 15, [5, 82, 27, 88, 68], ⟨358, true, (12533/125000)⟩⟩, ⟨.polynomial 16, [18, 2, 27, 83, 67], ⟨489, true, (61233/500000)⟩⟩, ⟨.polynomial 81, [25, 6, 28, 15, 72], ⟨289, true, (385997/1000000)⟩⟩]
def state15 : List Endpoint := [⟨289, true, (385997/1000000)⟩, ⟨489, true, (61233/500000)⟩, ⟨358, true, (12533/125000)⟩, ⟨149, true, (63127/500000)⟩, ⟨589, true, (109567/1000000)⟩, ⟨359, true, (11447/100000)⟩, ⟨138, true, (106357/1000000)⟩, ⟨389, true, (21441/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 17, [31, 80, 102, 5, 58], ⟨59, true, (112629/1000000)⟩⟩, ⟨.polynomial 82, [40, 8, 30, 88, 74], ⟨789, true, (53649/500000)⟩⟩, ⟨.polynomial 18, [35, 82, 15, 86, 59], ⟨259, true, (124311/1000000)⟩⟩, ⟨.polynomial 83, [48, 113, 97, 35, 0, 12, 76], ⟨256, true, (51647/500000)⟩⟩, ⟨.polynomial 84, [101, 24, 53, 32, 18, 108, 76], ⟨278, true, (38213/200000)⟩⟩, ⟨.polynomial 20, [101, 24, 99, 26, 18, 110, 82], ⟨169, true, (69911/500000)⟩⟩, ⟨.polynomial 21, [54, 14, 93, 36, 11, 24, 74], ⟨357, true, (126297/1000000)⟩⟩, ⟨.polynomial 24, [28, 104, 89, 34, 111, 22, 71], ⟨17, true, (136863/1000000)⟩⟩]
def state16 : List Endpoint := [⟨17, true, (136863/1000000)⟩, ⟨357, true, (126297/1000000)⟩, ⟨169, true, (69911/500000)⟩, ⟨278, true, (38213/200000)⟩, ⟨256, true, (51647/500000)⟩, ⟨259, true, (124311/1000000)⟩, ⟨789, true, (53649/500000)⟩, ⟨59, true, (112629/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 85, [91, 105, 89, 23, 90, 4, 72], ⟨167, true, (99551/1000000)⟩⟩, ⟨.polynomial 25, [41, 103, 14, 118, 8, 52, 82], ⟨256, true, (106881/1000000)⟩⟩, ⟨.polynomial 86, [14, 118, 39, 107, 9, 5, 79], ⟨279, true, (68051/500000)⟩⟩, ⟨.polynomial 28, [20, 0, 112, 27, 35, 105, 87], ⟨367, true, (142299/1000000)⟩⟩, ⟨.polynomial 87, [117, 12, 112, 45, 32, 106, 88], ⟨468, true, (191613/1000000)⟩⟩, ⟨.polynomial 29, [114, 13, 31, 107, 113, 2, 89], ⟨678, true, (69783/500000)⟩⟩, ⟨.polynomial 30, [42, 101, 118, 30, 122, 104, 87], ⟨247, true, (2438/15625)⟩⟩, ⟨.polynomial 31, [42, 102, 112, 46, 123, 20, 80], ⟨57, true, (43749/250000)⟩⟩]
def state17 : List Endpoint := [⟨57, true, (43749/250000)⟩, ⟨247, true, (2438/15625)⟩, ⟨678, true, (69783/500000)⟩, ⟨468, true, (191613/1000000)⟩, ⟨367, true, (142299/1000000)⟩, ⟨279, true, (68051/500000)⟩, ⟨256, true, (106881/1000000)⟩, ⟨167, true, (99551/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 34, [114, 64, 19, 113, 29, 52, 78], ⟨157, true, (2743/20000)⟩⟩, ⟨.polynomial 88, [127, 15, 33, 35, 43, 51, 90], ⟨278, true, (196523/1000000)⟩⟩, ⟨.polynomial 89, [43, 66, 111, 57, 40, 105, 92], ⟨479, true, (110853/1000000)⟩⟩, ⟨.polynomial 37, [21, 58, 49, 106, 27, 67, 93], ⟨789, true, (6899/62500)⟩⟩, ⟨.polynomial 38, [129, 30, 114], ⟨29, true, (349433/1000000)⟩⟩, ⟨.polynomial 39, [30, 122, 9], ⟨37, true, (330207/1000000)⟩⟩, ⟨.polynomial 41, [126, 14, 104], ⟨14, true, (322863/1000000)⟩⟩, ⟨.polynomial 42, [128, 123, 10], ⟨48, true, (377613/1000000)⟩⟩]
def state18 : List Endpoint := [⟨48, true, (377613/1000000)⟩, ⟨14, true, (322863/1000000)⟩, ⟨37, true, (330207/1000000)⟩, ⟨29, true, (349433/1000000)⟩, ⟨789, true, (6899/62500)⟩, ⟨479, true, (110853/1000000)⟩, ⟨278, true, (196523/1000000)⟩, ⟨157, true, (2743/20000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨48, true, (377613/1000000)⟩, ⟨14, true, (322863/1000000)⟩, ⟨37, true, (330207/1000000)⟩, ⟨29, true, (349433/1000000)⟩, ⟨789, true, (6899/62500)⟩, ⟨479, true, (110853/1000000)⟩, ⟨278, true, (196523/1000000)⟩, ⟨157, true, (2743/20000)⟩, ⟨57, true, (43749/250000)⟩, ⟨247, true, (2438/15625)⟩, ⟨678, true, (69783/500000)⟩, ⟨367, true, (142299/1000000)⟩, ⟨279, true, (68051/500000)⟩, ⟨256, true, (106881/1000000)⟩, ⟨167, true, (99551/1000000)⟩, ⟨357, true, (126297/1000000)⟩, ⟨169, true, (69911/500000)⟩, ⟨259, true, (124311/1000000)⟩, ⟨59, true, (112629/1000000)⟩, ⟨489, true, (61233/500000)⟩, ⟨358, true, (12533/125000)⟩, ⟨149, true, (63127/500000)⟩, ⟨589, true, (109567/1000000)⟩, ⟨359, true, (11447/100000)⟩, ⟨138, true, (106357/1000000)⟩, ⟨389, true, (21441/200000)⟩, ⟨38, true, (25667/250000)⟩, ⟨36, true, (23727/250000)⟩, ⟨69, true, (163433/1000000)⟩, ⟨15, true, (5711/50000)⟩, ⟨456, true, (326377/1000000)⟩, ⟨37, false, (265941/500000)⟩, ⟨89, true, (721171/1000000)⟩, ⟨58, true, (176129/250000)⟩, ⟨39, true, (721171/1000000)⟩, ⟨35, true, (176129/250000)⟩, ⟨146, false, (568289/1000000)⟩, ⟨179, true, (31261/200000)⟩, ⟨79, true, (213533/1000000)⟩, ⟨27, false, (46023/100000)⟩, ⟨679, true, (121321/1000000)⟩, ⟨237, true, (89129/500000)⟩, ⟨356, false, (627789/1000000)⟩, ⟨456, false, (288253/500000)⟩, ⟨579, true, (94913/1000000)⟩, ⟨578, true, (20901/125000)⟩, ⟨567, true, (52333/500000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (23329/31250)⟩, ⟨235, false, (23329/31250)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨89, false, (109437/125000)⟩, ⟨58, false, (109437/125000)⟩, ⟨49, false, (650311691/781250000)⟩, ⟨48, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨34, false, (5208095073/6250000000)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨23, false, (1609444381/3906250000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨349, true, (74547939641/343750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 21, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 47, 53, 54, 55, 56, 61, 62, 63, 64, 65, 66, 70, 71, 72, 73, 75, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 108, 109, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 132, 133, 134] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 44, [88, 87, 10], ⟨78, true, (162783/500000)⟩⟩, ⟨.polynomial 46, [42, 13, 76], ⟨239, true, (1273/3125)⟩⟩, ⟨.polynomial 47, [11, 14, 7], ⟨249, true, (402987/1000000)⟩⟩, ⟨.polynomial 90, [86, 85, 17], ⟨127, true, (285551/1000000)⟩⟩, ⟨.polynomial 50, [87, 85, 20], ⟨129, true, (162911/500000)⟩⟩, ⟨.polynomial 51, [11, 17, 9], ⟨289, true, (443009/1000000)⟩⟩, ⟨.polynomial 52, [17, 81, 46], ⟨369, true, (17831/50000)⟩⟩, ⟨.polynomial 91, [53, 52, 17], ⟨568, true, (5143/12500)⟩⟩]
def state19 : List Endpoint := [⟨568, true, (5143/12500)⟩, ⟨369, true, (17831/50000)⟩, ⟨289, true, (443009/1000000)⟩, ⟨129, true, (162911/500000)⟩, ⟨127, true, (285551/1000000)⟩, ⟨249, true, (402987/1000000)⟩, ⟨239, true, (1273/3125)⟩, ⟨78, true, (162783/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 53, [77, 45, 12], ⟨189, true, (359689/1000000)⟩⟩, ⟨.polynomial 54, [19, 49, 13], ⟨689, true, (371271/1000000)⟩⟩, ⟨.polynomial 92, [40, 52], ⟨345, true, (126087/1000000)⟩⟩, ⟨.polynomial 93, [41, 47], ⟨145, true, (14507/100000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,9, false⟩, [51, 94, 100, 106, 30, 29, 56], ⟨569, true, (104433/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [52, 95, 101, 107, 102, 8, 50], ⟨169, true, (152839/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [81, 95, 42, 108, 22, 98, 58], ⟨567, true, (1071/10000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,5, true⟩, [46, 26, 103, 42, 50, 23], ⟨56, true, (154411/1000000)⟩⟩]
def state20 : List Endpoint := [⟨56, true, (154411/1000000)⟩, ⟨567, true, (1071/10000)⟩, ⟨169, true, (152839/1000000)⟩, ⟨569, true, (104433/1000000)⟩, ⟨145, true, (14507/100000)⟩, ⟨345, true, (126087/1000000)⟩, ⟨689, true, (371271/1000000)⟩, ⟨189, true, (359689/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 0,9, true⟩, [47, 27, 104, 43, 50, 54], ⟨69, true, (164199/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [48, 28, 105, 44, 46, 94, 24], ⟨156, true, (87673/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [82, 11, 1, 45, 18, 97, 37], ⟨468, true, (43479/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,2, true⟩, [83, 94, 57, 21, 87, 86], ⟨27, false, (456029/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [84, 95, 58, 22, 46, 79], ⟨78, false, (264629/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,9, false⟩, [85, 96, 59, 23, 24, 77], ⟨279, false, (330943/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [86, 97, 60, 24, 55, 42, 44], ⟨578, true, (170953/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [83, 15, 110, 7, 88, 43], ⟨356, false, (305307/500000)⟩⟩]
def state21 : List Endpoint := [⟨356, false, (305307/500000)⟩, ⟨578, true, (170953/1000000)⟩, ⟨279, false, (330943/1000000)⟩, ⟨78, false, (264629/500000)⟩, ⟨27, false, (456029/1000000)⟩, ⟨468, true, (43479/200000)⟩, ⟨156, true, (87673/500000)⟩, ⟨69, true, (164199/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [84, 16, 111, 8, 88, 47, 49], ⟨369, false, (35651/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 5,8, false⟩, [85, 17, 112, 9, 85], ⟨568, false, (125617/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [5, 36, 113, 114, 34, 59], ⟨56, true, (30909/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, true⟩, [6, 37, 114, 115, 65, 59], ⟨69, true, (41061/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [87, 18, 0, 115, 54, 62], ⟨36, true, (95867/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [88, 19, 1, 116, 124, 115, 27], ⟨236, true, (126393/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [89, 34, 68, 29, 125, 116, 28], ⟨237, true, (209899/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [88, 46, 115, 0, 112, 24, 18], ⟨679, true, (25811/200000)⟩⟩]
def state22 : List Endpoint := [⟨679, true, (25811/200000)⟩, ⟨237, true, (209899/1000000)⟩, ⟨236, true, (126393/1000000)⟩, ⟨36, true, (95867/1000000)⟩, ⟨69, true, (41061/250000)⟩, ⟨56, true, (30909/200000)⟩, ⟨568, false, (125617/200000)⟩, ⟨369, false, (35651/62500)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨679, true, (25811/200000)⟩, ⟨237, true, (209899/1000000)⟩, ⟨236, true, (126393/1000000)⟩, ⟨36, true, (95867/1000000)⟩, ⟨69, true, (41061/250000)⟩, ⟨56, true, (30909/200000)⟩, ⟨568, false, (125617/200000)⟩, ⟨369, false, (35651/62500)⟩, ⟨356, false, (305307/500000)⟩, ⟨578, true, (170953/1000000)⟩, ⟨279, false, (330943/1000000)⟩, ⟨27, false, (456029/1000000)⟩, ⟨468, true, (43479/200000)⟩, ⟨156, true, (87673/500000)⟩, ⟨567, true, (1071/10000)⟩, ⟨169, true, (152839/1000000)⟩, ⟨145, true, (14507/100000)⟩, ⟨345, true, (126087/1000000)⟩, ⟨189, true, (359689/1000000)⟩, ⟨289, true, (443009/1000000)⟩, ⟨129, true, (162911/500000)⟩, ⟨127, true, (285551/1000000)⟩, ⟨249, true, (402987/1000000)⟩, ⟨78, true, (162783/500000)⟩, ⟨14, true, (322863/1000000)⟩, ⟨479, true, (110853/1000000)⟩, ⟨278, true, (196523/1000000)⟩, ⟨57, true, (43749/250000)⟩, ⟨247, true, (2438/15625)⟩, ⟨678, true, (69783/500000)⟩, ⟨367, true, (142299/1000000)⟩, ⟨279, true, (68051/500000)⟩, ⟨256, true, (106881/1000000)⟩, ⟨167, true, (99551/1000000)⟩, ⟨259, true, (124311/1000000)⟩, ⟨59, true, (112629/1000000)⟩, ⟨149, true, (63127/500000)⟩, ⟨138, true, (106357/1000000)⟩, ⟨389, true, (21441/200000)⟩, ⟨38, true, (25667/250000)⟩, ⟨15, true, (5711/50000)⟩, ⟨456, true, (326377/1000000)⟩, ⟨89, true, (721171/1000000)⟩, ⟨456, false, (288253/500000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (23329/31250)⟩, ⟨235, false, (23329/31250)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨89, false, (109437/125000)⟩, ⟨58, false, (109437/125000)⟩, ⟨49, false, (650311691/781250000)⟩, ⟨48, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨34, false, (5208095073/6250000000)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨23, false, (1609444381/3906250000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨349, true, (74547939641/343750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 17, 18, 20, 21, 23, 26, 27, 28, 29, 31, 33, 37, 38, 40, 41, 42, 43, 44, 45, 46, 49, 50, 53, 56, 57, 58, 61, 62, 64, 75, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [51, 69, 21, 28, 34, 70, 67], ⟨579, true, (48167/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [49, 10, 27, 82, 21, 68, 19], ⟨179, true, (170493/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [49, 17, 80, 82, 84, 24], ⟨246, true, (179197/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [50, 18, 81, 83, 86, 40, 41], ⟨368, true, (48751/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [51, 19, 82, 84, 55, 40], ⟨146, false, (8864/15625)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [12, 5, 77, 35, 22, 46, 75], ⟨457, true, (27707/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [49, 20, 74, 0, 30, 46, 93], ⟨17, true, (1113/8000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [2, 40, 75, 76, 83, 44, 3], ⟨378, true, (95927/1000000)⟩⟩]
def state23 : List Endpoint := [⟨378, true, (95927/1000000)⟩, ⟨17, true, (1113/8000)⟩, ⟨457, true, (27707/200000)⟩, ⟨146, false, (8864/15625)⟩, ⟨368, true, (48751/500000)⟩, ⟨246, true, (179197/1000000)⟩, ⟨179, true, (170493/1000000)⟩, ⟨579, true, (48167/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,9, true⟩, [14, 37, 17, 22, 43, 12, 50], ⟨79, true, (46089/200000)⟩⟩, ⟨.polynomial 59, [94, 23], ⟨35, true, (14139/20000)⟩⟩, ⟨.polynomial 60, [95, 10], ⟨39, true, (145781/200000)⟩⟩, ⟨.polynomial 61, [96, 25], ⟨58, true, (14139/20000)⟩⟩, ⟨.polynomial 62, [97, 12], ⟨89, true, (145781/200000)⟩⟩, ⟨.polynomial 63, [104, 102, 10], ⟨24, true, (365197/1000000)⟩⟩, ⟨.polynomial 64, [105, 19, 46], ⟨25, true, (177213/500000)⟩⟩, ⟨.polynomial 0, [106, 19, 93], ⟨29, true, (87561/250000)⟩⟩]
def state24 : List Endpoint := [⟨29, true, (87561/250000)⟩, ⟨25, true, (177213/500000)⟩, ⟨24, true, (365197/1000000)⟩, ⟨89, true, (145781/200000)⟩, ⟨58, true, (14139/20000)⟩, ⟨39, true, (145781/200000)⟩, ⟨35, true, (14139/20000)⟩, ⟨79, true, (46089/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 94, [19, 103, 89], ⟨13, true, (281867/1000000)⟩⟩, ⟨.polynomial 65, [20, 102, 47], ⟨37, true, (165583/500000)⟩⟩, ⟨.polynomial 66, [79, 9, 90], ⟨37, false, (51497/100000)⟩⟩, ⟨.polynomial 67, [107, 46, 13], ⟨45, true, (406531/1000000)⟩⟩, ⟨.polynomial 68, [108, 13, 89], ⟨14, true, (2601/8000)⟩⟩, ⟨.polynomial 69, [110, 105, 33], ⟨48, true, (80679/200000)⟩⟩, ⟨.polynomial 70, [110, 13, 47], ⟨49, true, (217149/500000)⟩⟩, ⟨.polynomial 72, [25, 103, 96], ⟨123, true, (312393/1000000)⟩⟩]
def state25 : List Endpoint := [⟨123, true, (312393/1000000)⟩, ⟨49, true, (217149/500000)⟩, ⟨48, true, (80679/200000)⟩, ⟨14, true, (2601/8000)⟩, ⟨45, true, (406531/1000000)⟩, ⟨37, false, (51497/100000)⟩, ⟨37, true, (165583/500000)⟩, ⟨13, true, (281867/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 73, [25, 55, 96], ⟨239, true, (439001/1000000)⟩⟩, ⟨.polynomial 74, [57, 105, 38], ⟨125, true, (375227/1000000)⟩⟩, ⟨.polynomial 76, [106, 104, 41], ⟨129, true, (338839/1000000)⟩⟩, ⟨.polynomial 95, [57, 99, 27], ⟨369, true, (182177/500000)⟩⟩, ⟨.polynomial 77, [22, 96, 42], ⟨456, true, (67727/200000)⟩⟩, ⟨.polynomial 3, [19, 115, 12, 64, 90], ⟨15, true, (58141/500000)⟩⟩, ⟨.polynomial 96, [20, 115, 33, 57, 11], ⟨56, true, (160247/1000000)⟩⟩, ⟨.polynomial 78, [34, 22, 20, 116, 12], ⟨69, true, (87267/500000)⟩⟩]
def state26 : List Endpoint := [⟨69, true, (87267/500000)⟩, ⟨56, true, (160247/1000000)⟩, ⟨15, true, (58141/500000)⟩, ⟨456, true, (67727/200000)⟩, ⟨369, true, (182177/500000)⟩, ⟨129, true, (338839/1000000)⟩, ⟨125, true, (375227/1000000)⟩, ⟨239, true, (439001/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 79, [71, 0, 21, 116, 88], ⟨36, true, (19579/200000)⟩⟩, ⟨.polynomial 80, [125, 71, 22, 116, 86], ⟨38, true, (104159/1000000)⟩⟩, ⟨.polynomial 7, [0, 109, 23, 110, 97], ⟨389, true, (108457/1000000)⟩⟩, ⟨.polynomial 9, [11, 111, 118, 112, 90], ⟨138, true, (53679/500000)⟩⟩, ⟨.polynomial 11, [26, 106, 71, 53, 96], ⟨359, true, (23173/200000)⟩⟩, ⟨.polynomial 12, [25, 107, 72, 108, 97], ⟨589, true, (1726/15625)⟩⟩, ⟨.polynomial 13, [120, 105, 11, 54, 87], ⟨149, true, (17093/125000)⟩⟩, ⟨.polynomial 15, [5, 110, 27, 115, 98], ⟨358, true, (6297/62500)⟩⟩]
def state27 : List Endpoint := [⟨358, true, (6297/62500)⟩, ⟨149, true, (17093/125000)⟩, ⟨589, true, (1726/15625)⟩, ⟨359, true, (23173/200000)⟩, ⟨138, true, (53679/500000)⟩, ⟨389, true, (108457/1000000)⟩, ⟨38, true, (104159/1000000)⟩, ⟨36, true, (19579/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨358, true, (6297/62500)⟩, ⟨149, true, (17093/125000)⟩, ⟨589, true, (1726/15625)⟩, ⟨359, true, (23173/200000)⟩, ⟨138, true, (53679/500000)⟩, ⟨389, true, (108457/1000000)⟩, ⟨38, true, (104159/1000000)⟩, ⟨36, true, (19579/200000)⟩, ⟨69, true, (87267/500000)⟩, ⟨56, true, (160247/1000000)⟩, ⟨15, true, (58141/500000)⟩, ⟨456, true, (67727/200000)⟩, ⟨369, true, (182177/500000)⟩, ⟨129, true, (338839/1000000)⟩, ⟨125, true, (375227/1000000)⟩, ⟨239, true, (439001/1000000)⟩, ⟨49, true, (217149/500000)⟩, ⟨48, true, (80679/200000)⟩, ⟨14, true, (2601/8000)⟩, ⟨45, true, (406531/1000000)⟩, ⟨37, false, (51497/100000)⟩, ⟨37, true, (165583/500000)⟩, ⟨29, true, (87561/250000)⟩, ⟨25, true, (177213/500000)⟩, ⟨24, true, (365197/1000000)⟩, ⟨89, true, (145781/200000)⟩, ⟨58, true, (14139/20000)⟩, ⟨39, true, (145781/200000)⟩, ⟨35, true, (14139/20000)⟩, ⟨79, true, (46089/200000)⟩, ⟨378, true, (95927/1000000)⟩, ⟨457, true, (27707/200000)⟩, ⟨368, true, (48751/500000)⟩, ⟨179, true, (170493/1000000)⟩, ⟨579, true, (48167/500000)⟩, ⟨679, true, (25811/200000)⟩, ⟨237, true, (209899/1000000)⟩, ⟨236, true, (126393/1000000)⟩, ⟨369, false, (35651/62500)⟩, ⟨356, false, (305307/500000)⟩, ⟨279, false, (330943/1000000)⟩, ⟨27, false, (456029/1000000)⟩, ⟨567, true, (1071/10000)⟩, ⟨289, true, (443009/1000000)⟩, ⟨127, true, (285551/1000000)⟩, ⟨249, true, (402987/1000000)⟩, ⟨78, true, (162783/500000)⟩, ⟨247, true, (2438/15625)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (23329/31250)⟩, ⟨235, false, (23329/31250)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨89, false, (109437/125000)⟩, ⟨58, false, (109437/125000)⟩, ⟨49, false, (650311691/781250000)⟩, ⟨48, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨34, false, (5208095073/6250000000)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨23, false, (1609444381/3906250000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨349, true, (74547939641/343750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 36, 38, 39, 40, 41, 42, 47, 48, 50, 51, 54, 59, 61, 62, 63, 68, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 16, [17, 2, 25, 75, 61], ⟨489, true, (5133/40000)⟩⟩, ⟨.polynomial 17, [28, 72, 91, 4, 51], ⟨59, true, (5693/50000)⟩⟩, ⟨.polynomial 82, [31, 7, 27, 78, 67], ⟨789, true, (110663/1000000)⟩⟩, ⟨.polynomial 18, [48, 74, 16, 77, 52], ⟨259, true, (130487/1000000)⟩⟩, ⟨.polynomial 21, [38, 10, 80, 30, 7, 50, 64], ⟨357, true, (129643/1000000)⟩⟩, ⟨.polynomial 97, [75, 32, 35, 95, 9, 34, 65], ⟨137, true, (28969/250000)⟩⟩, ⟨.polynomial 24, [24, 91, 79, 29, 98, 20, 62], ⟨17, true, (28433/200000)⟩⟩, ⟨.polynomial 25, [35, 89, 10, 102, 5, 44, 72], ⟨256, true, (54217/500000)⟩⟩]
def state28 : List Endpoint := [⟨256, true, (54217/500000)⟩, ⟨17, true, (28433/200000)⟩, ⟨137, true, (28969/250000)⟩, ⟨357, true, (129643/1000000)⟩, ⟨259, true, (130487/1000000)⟩, ⟨789, true, (110663/1000000)⟩, ⟨59, true, (5693/50000)⟩, ⟨489, true, (5133/40000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 27, [11, 102, 6, 44, 35, 93, 74], ⟨279, true, (141601/1000000)⟩⟩, ⟨.polynomial 98, [80, 56, 10, 94, 83, 53, 49], ⟨145, true, (81259/500000)⟩⟩, ⟨.polynomial 28, [17, 1, 99, 25, 31, 92, 78], ⟨367, true, (154467/1000000)⟩⟩, ⟨.polynomial 99, [102, 2, 100, 24, 4, 93, 79], ⟨167, true, (104623/1000000)⟩⟩, ⟨.polynomial 29, [101, 55, 58, 94, 100, 3, 80], ⟨678, true, (152947/1000000)⟩⟩, ⟨.polynomial 100, [30, 25, 12, 20, 29, 45, 73], ⟨346, true, (57649/250000)⟩⟩, ⟨.polynomial 30, [38, 90, 106, 29, 108, 93, 79], ⟨247, true, (161371/1000000)⟩⟩, ⟨.polynomial 101, [24, 91, 57, 42, 104, 18, 53], ⟨57, true, (90937/500000)⟩⟩]
def state29 : List Endpoint := [⟨57, true, (90937/500000)⟩, ⟨247, true, (161371/1000000)⟩, ⟨346, true, (57649/250000)⟩, ⟨678, true, (152947/1000000)⟩, ⟨167, true, (104623/1000000)⟩, ⟨367, true, (154467/1000000)⟩, ⟨145, true, (81259/500000)⟩, ⟨279, true, (141601/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 34, [102, 50, 17, 101, 29, 47, 70], ⟨157, true, (29247/200000)⟩⟩, ⟨.polynomial 88, [113, 14, 32, 63, 39, 47, 82], ⟨278, true, (222817/1000000)⟩⟩, ⟨.polynomial 37, [18, 47, 44, 94, 24, 52, 84], ⟨789, true, (56519/500000)⟩⟩, ⟨.polynomial 102, [38, 0, 94, 48, 36, 53, 80], ⟨479, true, (60677/500000)⟩⟩, ⟨.polynomial 38, [115, 28, 102], ⟨29, true, (180267/500000)⟩⟩, ⟨.polynomial 39, [28, 110, 10], ⟨37, true, (172681/500000)⟩⟩, ⟨.polynomial 41, [114, 15, 95], ⟨14, true, (65633/200000)⟩⟩, ⟨.polynomial 44, [112, 111, 10], ⟨78, true, (338947/1000000)⟩⟩]
def state30 : List Endpoint := [⟨78, true, (338947/1000000)⟩, ⟨14, true, (65633/200000)⟩, ⟨37, true, (172681/500000)⟩, ⟨29, true, (180267/500000)⟩, ⟨479, true, (60677/500000)⟩, ⟨789, true, (56519/500000)⟩, ⟨278, true, (222817/1000000)⟩, ⟨157, true, (29247/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 46, [60, 15, 100], ⟨239, true, (889/2000)⟩⟩, ⟨.polynomial 47, [10, 16, 5], ⟨249, true, (212163/500000)⟩⟩, ⟨.polynomial 90, [110, 109, 14], ⟨127, true, (290623/1000000)⟩⟩, ⟨.polynomial 51, [9, 18, 8], ⟨289, true, (29841/62500)⟩⟩, ⟨.polynomial 103, [22, 104, 61], ⟨139, true, (379369/1000000)⟩⟩, ⟨.polynomial 52, [18, 105, 64], ⟨369, true, (188261/500000)⟩⟩, ⟨.polynomial 53, [100, 63, 11], ⟨189, true, (376531/1000000)⟩⟩, ⟨.polynomial 54, [18, 66, 12], ⟨689, true, (2469/6250)⟩⟩]
def state31 : List Endpoint := [⟨689, true, (2469/6250)⟩, ⟨189, true, (376531/1000000)⟩, ⟨369, true, (188261/500000)⟩, ⟨139, true, (379369/1000000)⟩, ⟨289, true, (29841/62500)⟩, ⟨127, true, (290623/1000000)⟩, ⟨249, true, (212163/500000)⟩, ⟨239, true, (889/2000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨689, true, (2469/6250)⟩, ⟨189, true, (376531/1000000)⟩, ⟨369, true, (188261/500000)⟩, ⟨139, true, (379369/1000000)⟩, ⟨289, true, (29841/62500)⟩, ⟨127, true, (290623/1000000)⟩, ⟨249, true, (212163/500000)⟩, ⟨239, true, (889/2000)⟩, ⟨78, true, (338947/1000000)⟩, ⟨14, true, (65633/200000)⟩, ⟨37, true, (172681/500000)⟩, ⟨29, true, (180267/500000)⟩, ⟨479, true, (60677/500000)⟩, ⟨789, true, (56519/500000)⟩, ⟨278, true, (222817/1000000)⟩, ⟨157, true, (29247/200000)⟩, ⟨57, true, (90937/500000)⟩, ⟨247, true, (161371/1000000)⟩, ⟨346, true, (57649/250000)⟩, ⟨678, true, (152947/1000000)⟩, ⟨367, true, (154467/1000000)⟩, ⟨145, true, (81259/500000)⟩, ⟨279, true, (141601/1000000)⟩, ⟨256, true, (54217/500000)⟩, ⟨357, true, (129643/1000000)⟩, ⟨259, true, (130487/1000000)⟩, ⟨59, true, (5693/50000)⟩, ⟨489, true, (5133/40000)⟩, ⟨358, true, (6297/62500)⟩, ⟨589, true, (1726/15625)⟩, ⟨138, true, (53679/500000)⟩, ⟨389, true, (108457/1000000)⟩, ⟨38, true, (104159/1000000)⟩, ⟨36, true, (19579/200000)⟩, ⟨69, true, (87267/500000)⟩, ⟨15, true, (58141/500000)⟩, ⟨456, true, (67727/200000)⟩, ⟨129, true, (338839/1000000)⟩, ⟨48, true, (80679/200000)⟩, ⟨37, false, (51497/100000)⟩, ⟨58, true, (14139/20000)⟩, ⟨39, true, (145781/200000)⟩, ⟨79, true, (46089/200000)⟩, ⟨179, true, (170493/1000000)⟩, ⟨579, true, (48167/500000)⟩, ⟨356, false, (305307/500000)⟩, ⟨27, false, (456029/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (23329/31250)⟩, ⟨235, false, (23329/31250)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨89, false, (109437/125000)⟩, ⟨58, false, (109437/125000)⟩, ⟨49, false, (650311691/781250000)⟩, ⟨48, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨34, false, (5208095073/6250000000)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨23, false, (1609444381/3906250000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨349, true, (74547939641/343750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 27, 28, 30, 31, 32, 34, 36, 37, 38, 39, 40, 42, 43, 45, 49, 52, 58, 59, 61, 65, 66, 71, 73, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 92, [36, 45], ⟨345, true, (34127/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,9, false⟩, [47, 83, 89, 95, 27, 26, 45], ⟨569, true, (106873/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [69, 83, 36, 96, 18, 86, 46], ⟨567, true, (54247/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,9, true⟩, [42, 23, 91, 36, 44, 45], ⟨69, true, (87721/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [43, 24, 92, 37, 39, 81, 19], ⟨156, true, (180511/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [44, 25, 93, 38, 94, 8, 48], ⟨169, true, (159447/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [70, 8, 2, 39, 44, 85, 33], ⟨468, true, (236519/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,2, true⟩, [71, 82, 49, 17, 75, 74], ⟨27, false, (56647/125000)⟩⟩]
def state32 : List Endpoint := [⟨27, false, (56647/125000)⟩, ⟨468, true, (236519/1000000)⟩, ⟨169, true, (159447/1000000)⟩, ⟨156, true, (180511/1000000)⟩, ⟨69, true, (87721/500000)⟩, ⟨567, true, (54247/500000)⟩, ⟨569, true, (106873/1000000)⟩, ⟨345, true, (34127/250000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [72, 83, 50, 18, 40, 67], ⟨78, false, (509117/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,9, false⟩, [73, 84, 51, 19, 20, 65], ⟨279, false, (316217/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [74, 85, 52, 20, 50, 38, 39], ⟨578, true, (85997/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [72, 23, 53, 102, 43, 90, 42], ⟨378, true, (96353/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [72, 1, 20, 28, 77, 40], ⟨357, false, (66773/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [4, 32, 100, 101, 29, 53], ⟨56, true, (4059/25000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [5, 33, 101, 102, 79, 1, 42], ⟨356, false, (119683/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [74, 15, 11, 102, 47, 56], ⟨36, true, (983/10000)⟩⟩]
def state33 : List Endpoint := [⟨36, true, (983/10000)⟩, ⟨356, false, (119683/200000)⟩, ⟨56, true, (4059/25000)⟩, ⟨357, false, (66773/200000)⟩, ⟨378, true, (96353/1000000)⟩, ⟨578, true, (85997/500000)⟩, ⟨279, false, (316217/1000000)⟩, ⟨78, false, (509117/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [75, 16, 12, 103, 111, 102, 23], ⟨236, true, (65169/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 3,9, true⟩, [76, 17, 13, 104, 81, 48], ⟨369, false, (559609/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [77, 31, 60, 26, 113, 104, 25], ⟨237, true, (114541/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [76, 43, 103, 0, 100, 21, 17], ⟨679, true, (132577/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [74, 92, 25, 37, 45, 93, 90], ⟨579, true, (3031/31250)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [72, 10, 35, 105, 58, 91, 22], ⟨179, true, (43837/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [72, 16, 103, 105, 107, 28], ⟨246, true, (182683/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [73, 17, 104, 106, 109, 53, 54], ⟨368, true, (9787/100000)⟩⟩]
def state34 : List Endpoint := [⟨368, true, (9787/100000)⟩, ⟨246, true, (182683/1000000)⟩, ⟨179, true, (43837/250000)⟩, ⟨579, true, (3031/31250)⟩, ⟨679, true, (132577/1000000)⟩, ⟨237, true, (114541/500000)⟩, ⟨369, false, (559609/1000000)⟩, ⟨236, true, (65169/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [9, 21, 44, 48, 65, 50, 20], ⟨79, true, (23871/100000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [7, 5, 100, 45, 24, 61, 98], ⟨457, true, (2252/15625)⟩⟩, ⟨.polynomial 59, [114, 23], ⟨35, true, (88543/125000)⟩⟩, ⟨.polynomial 60, [115, 7], ⟨39, true, (732427/1000000)⟩⟩, ⟨.polynomial 61, [116, 25], ⟨58, true, (88543/125000)⟩⟩, ⟨.polynomial 62, [117, 9], ⟨89, true, (732427/1000000)⟩⟩, ⟨.polynomial 63, [124, 122, 7], ⟨24, true, (368683/1000000)⟩⟩, ⟨.polynomial 64, [125, 17, 54], ⟨25, true, (181897/500000)⟩⟩]
def state35 : List Endpoint := [⟨25, true, (181897/500000)⟩, ⟨24, true, (368683/1000000)⟩, ⟨89, true, (732427/1000000)⟩, ⟨58, true, (88543/125000)⟩, ⟨39, true, (732427/1000000)⟩, ⟨35, true, (88543/125000)⟩, ⟨457, true, (2252/15625)⟩, ⟨79, true, (23871/100000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨25, true, (181897/500000)⟩, ⟨24, true, (368683/1000000)⟩, ⟨89, true, (732427/1000000)⟩, ⟨58, true, (88543/125000)⟩, ⟨39, true, (732427/1000000)⟩, ⟨35, true, (88543/125000)⟩, ⟨457, true, (2252/15625)⟩, ⟨79, true, (23871/100000)⟩, ⟨368, true, (9787/100000)⟩, ⟨179, true, (43837/250000)⟩, ⟨579, true, (3031/31250)⟩, ⟨679, true, (132577/1000000)⟩, ⟨237, true, (114541/500000)⟩, ⟨369, false, (559609/1000000)⟩, ⟨236, true, (65169/500000)⟩, ⟨36, true, (983/10000)⟩, ⟨356, false, (119683/200000)⟩, ⟨378, true, (96353/1000000)⟩, ⟨279, false, (316217/1000000)⟩, ⟨78, false, (509117/1000000)⟩, ⟨27, false, (56647/125000)⟩, ⟨468, true, (236519/1000000)⟩, ⟨169, true, (159447/1000000)⟩, ⟨156, true, (180511/1000000)⟩, ⟨69, true, (87721/500000)⟩, ⟨567, true, (54247/500000)⟩, ⟨345, true, (34127/250000)⟩, ⟨289, true, (29841/62500)⟩, ⟨127, true, (290623/1000000)⟩, ⟨249, true, (212163/500000)⟩, ⟨78, true, (338947/1000000)⟩, ⟨14, true, (65633/200000)⟩, ⟨479, true, (60677/500000)⟩, ⟨789, true, (56519/500000)⟩, ⟨57, true, (90937/500000)⟩, ⟨247, true, (161371/1000000)⟩, ⟨346, true, (57649/250000)⟩, ⟨367, true, (154467/1000000)⟩, ⟨145, true, (81259/500000)⟩, ⟨279, true, (141601/1000000)⟩, ⟨256, true, (54217/500000)⟩, ⟨59, true, (5693/50000)⟩, ⟨389, true, (108457/1000000)⟩, ⟨38, true, (104159/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (23329/31250)⟩, ⟨235, false, (23329/31250)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨89, false, (109437/125000)⟩, ⟨58, false, (109437/125000)⟩, ⟨49, false, (650311691/781250000)⟩, ⟨48, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨34, false, (5208095073/6250000000)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨23, false, (1609444381/3906250000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨349, true, (74547939641/343750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 20, 22, 23, 24, 25, 26, 27, 28, 29, 31, 36, 37, 38, 40, 41, 44, 45, 48, 49, 50, 52, 53, 54, 55, 58, 63, 64, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 0, [91, 24, 78], ⟨29, true, (180721/500000)⟩⟩, ⟨.polynomial 1, [16, 90, 37], ⟨34, true, (52737/125000)⟩⟩, ⟨.polynomial 94, [17, 89, 75], ⟨13, true, (2843/10000)⟩⟩, ⟨.polynomial 65, [18, 88, 40], ⟨37, true, (345767/1000000)⟩⟩, ⟨.polynomial 66, [65, 11, 76], ⟨37, false, (101341/200000)⟩⟩, ⟨.polynomial 67, [93, 39, 11], ⟨45, true, (209501/500000)⟩⟩, ⟨.polynomial 69, [95, 90, 27], ⟨48, true, (422519/1000000)⟩⟩, ⟨.polynomial 70, [95, 14, 39], ⟨49, true, (56633/125000)⟩⟩]
def state36 : List Endpoint := [⟨49, true, (56633/125000)⟩, ⟨48, true, (422519/1000000)⟩, ⟨45, true, (209501/500000)⟩, ⟨37, false, (101341/200000)⟩, ⟨37, true, (345767/1000000)⟩, ⟨13, true, (2843/10000)⟩, ⟨34, true, (52737/125000)⟩, ⟨29, true, (180721/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 72, [22, 88, 81], ⟨123, true, (158169/500000)⟩⟩, ⟨.polynomial 73, [21, 48, 81], ⟨239, true, (463683/1000000)⟩⟩, ⟨.polynomial 74, [50, 90, 33], ⟨125, true, (76389/200000)⟩⟩, ⟨.polynomial 76, [91, 89, 33], ⟨129, true, (345447/1000000)⟩⟩, ⟨.polynomial 95, [49, 84, 23], ⟨369, true, (95011/250000)⟩⟩, ⟨.polynomial 77, [19, 81, 38], ⟨456, true, (172811/500000)⟩⟩, ⟨.polynomial 3, [19, 100, 11, 55, 75], ⟨15, true, (117181/1000000)⟩⟩, ⟨.polynomial 96, [20, 100, 30, 49, 10], ⟨56, true, (165291/1000000)⟩⟩]
def state37 : List Endpoint := [⟨56, true, (165291/1000000)⟩, ⟨15, true, (117181/1000000)⟩, ⟨456, true, (172811/500000)⟩, ⟨369, true, (95011/250000)⟩, ⟨129, true, (345447/1000000)⟩, ⟨125, true, (76389/200000)⟩, ⟨239, true, (463683/1000000)⟩, ⟨123, true, (158169/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 78, [31, 23, 20, 101, 11], ⟨69, true, (90369/500000)⟩⟩, ⟨.polynomial 79, [60, 0, 21, 101, 73], ⟨36, true, (19861/200000)⟩⟩, ⟨.polynomial 80, [110, 60, 22, 101, 71], ⟨38, true, (52377/500000)⟩⟩, ⟨.polynomial 7, [0, 94, 23, 95, 82], ⟨389, true, (21801/200000)⟩⟩, ⟨.polynomial 9, [11, 96, 103, 97, 75], ⟨138, true, (107921/1000000)⟩⟩, ⟨.polynomial 11, [26, 91, 62, 47, 81], ⟨359, true, (58999/500000)⟩⟩, ⟨.polynomial 12, [25, 92, 63, 93, 82], ⟨589, true, (55409/500000)⟩⟩, ⟨.polynomial 13, [105, 90, 11, 61, 72], ⟨149, true, (72573/500000)⟩⟩]
def state38 : List Endpoint := [⟨149, true, (72573/500000)⟩, ⟨589, true, (55409/500000)⟩, ⟨359, true, (58999/500000)⟩, ⟨138, true, (107921/1000000)⟩, ⟨389, true, (21801/200000)⟩, ⟨38, true, (52377/500000)⟩, ⟨36, true, (19861/200000)⟩, ⟨69, true, (90369/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 15, [5, 95, 27, 100, 83], ⟨358, true, (100999/1000000)⟩⟩, ⟨.polynomial 16, [18, 2, 27, 96, 82], ⟨489, true, (131283/1000000)⟩⟩, ⟨.polynomial 17, [30, 93, 112, 4, 72], ⟨59, true, (57311/500000)⟩⟩, ⟨.polynomial 18, [56, 94, 15, 97, 72], ⟨259, true, (135403/1000000)⟩⟩, ⟨.polynomial 21, [38, 9, 100, 31, 6, 58, 84], ⟨357, true, (33133/250000)⟩⟩, ⟨.polynomial 97, [95, 33, 46, 115, 8, 36, 85], ⟨137, true, (58731/500000)⟩⟩, ⟨.polynomial 24, [61, 111, 99, 30, 118, 19, 82], ⟨17, true, (144743/1000000)⟩⟩, ⟨.polynomial 25, [36, 109, 9, 122, 4, 45, 92], ⟨256, true, (109479/1000000)⟩⟩]
def state39 : List Endpoint := [⟨256, true, (109479/1000000)⟩, ⟨17, true, (144743/1000000)⟩, ⟨137, true, (58731/500000)⟩, ⟨357, true, (33133/250000)⟩, ⟨259, true, (135403/1000000)⟩, ⟨59, true, (57311/500000)⟩, ⟨489, true, (131283/1000000)⟩, ⟨358, true, (100999/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 27, [10, 122, 5, 44, 36, 113, 94], ⟨279, true, (36337/250000)⟩⟩, ⟨.polynomial 98, [100, 68, 9, 114, 103, 61, 51], ⟨145, true, (175619/1000000)⟩⟩, ⟨.polynomial 28, [16, 1, 119, 24, 30, 112, 98], ⟨367, true, (162101/1000000)⟩⟩, ⟨.polynomial 99, [122, 2, 120, 23, 4, 113, 99], ⟨167, true, (26699/250000)⟩⟩, ⟨.polynomial 29, [121, 63, 66, 114, 120, 3, 100], ⟨678, true, (80807/500000)⟩⟩, ⟨.polynomial 100, [30, 24, 11, 19, 29, 45, 93], ⟨346, true, (248949/1000000)⟩⟩, ⟨.polynomial 30, [39, 110, 126, 28, 128, 113, 99], ⟨247, true, (10281/62500)⟩⟩, ⟨.polynomial 101, [23, 111, 64, 43, 124, 17, 52], ⟨57, true, (94539/500000)⟩⟩]
def state40 : List Endpoint := [⟨57, true, (94539/500000)⟩, ⟨247, true, (10281/62500)⟩, ⟨346, true, (248949/1000000)⟩, ⟨678, true, (80807/500000)⟩, ⟨167, true, (26699/250000)⟩, ⟨367, true, (162101/1000000)⟩, ⟨145, true, (175619/1000000)⟩, ⟨279, true, (36337/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨57, true, (94539/500000)⟩, ⟨247, true, (10281/62500)⟩, ⟨346, true, (248949/1000000)⟩, ⟨678, true, (80807/500000)⟩, ⟨167, true, (26699/250000)⟩, ⟨367, true, (162101/1000000)⟩, ⟨145, true, (175619/1000000)⟩, ⟨279, true, (36337/250000)⟩, ⟨256, true, (109479/1000000)⟩, ⟨17, true, (144743/1000000)⟩, ⟨137, true, (58731/500000)⟩, ⟨357, true, (33133/250000)⟩, ⟨259, true, (135403/1000000)⟩, ⟨59, true, (57311/500000)⟩, ⟨489, true, (131283/1000000)⟩, ⟨358, true, (100999/1000000)⟩, ⟨149, true, (72573/500000)⟩, ⟨589, true, (55409/500000)⟩, ⟨138, true, (107921/1000000)⟩, ⟨389, true, (21801/200000)⟩, ⟨38, true, (52377/500000)⟩, ⟨36, true, (19861/200000)⟩, ⟨69, true, (90369/500000)⟩, ⟨15, true, (117181/1000000)⟩, ⟨456, true, (172811/500000)⟩, ⟨129, true, (345447/1000000)⟩, ⟨239, true, (463683/1000000)⟩, ⟨48, true, (422519/1000000)⟩, ⟨45, true, (209501/500000)⟩, ⟨37, false, (101341/200000)⟩, ⟨34, true, (52737/125000)⟩, ⟨29, true, (180721/500000)⟩, ⟨58, true, (88543/125000)⟩, ⟨39, true, (732427/1000000)⟩, ⟨457, true, (2252/15625)⟩, ⟨79, true, (23871/100000)⟩, ⟨179, true, (43837/250000)⟩, ⟨579, true, (3031/31250)⟩, ⟨679, true, (132577/1000000)⟩, ⟨237, true, (114541/500000)⟩, ⟨356, false, (119683/200000)⟩, ⟨378, true, (96353/1000000)⟩, ⟨78, false, (509117/1000000)⟩, ⟨27, false, (56647/125000)⟩, ⟨345, true, (34127/250000)⟩, ⟨78, true, (338947/1000000)⟩, ⟨789, true, (56519/500000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (23329/31250)⟩, ⟨235, false, (23329/31250)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨89, false, (109437/125000)⟩, ⟨58, false, (109437/125000)⟩, ⟨49, false, (650311691/781250000)⟩, ⟨48, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨23, false, (1609444381/3906250000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨349, true, (74547939641/343750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 26, 28, 30, 33, 34, 35, 38, 39, 43, 44, 46, 47, 49, 50, 51, 52, 56, 57, 59, 60, 66, 70, 73, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 34, [84, 37, 16, 83, 25, 34, 53], ⟨157, true, (75479/500000)⟩⟩, ⟨.polynomial 88, [95, 47, 27, 46, 32, 42, 65], ⟨278, true, (24153/100000)⟩⟩, ⟨.polynomial 89, [32, 39, 46, 37, 30, 76, 67], ⟨479, true, (16053/125000)⟩⟩, ⟨.polynomial 37, [18, 38, 35, 77, 23, 40, 68], ⟨789, true, (28587/250000)⟩⟩, ⟨.polynomial 39, [25, 91, 9], ⟨37, true, (177203/500000)⟩⟩, ⟨.polynomial 40, [0, 69, 79], ⟨79, false, (391009/1000000)⟩⟩, ⟨.polynomial 40, [1, 70, 41], ⟨379, false, (245299/1000000)⟩⟩, ⟨.polynomial 41, [97, 16, 78], ⟨14, true, (330743/1000000)⟩⟩]
def state41 : List Endpoint := [⟨14, true, (330743/1000000)⟩, ⟨379, false, (245299/1000000)⟩, ⟨79, false, (391009/1000000)⟩, ⟨37, true, (177203/500000)⟩, ⟨789, true, (28587/250000)⟩, ⟨479, true, (16053/125000)⟩, ⟨278, true, (24153/100000)⟩, ⟨157, true, (75479/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 44, [95, 94, 11], ⟨78, true, (173807/500000)⟩⟩, ⟨.polynomial 46, [48, 16, 83], ⟨239, true, (46743/100000)⟩⟩, ⟨.polynomial 47, [11, 17, 7], ⟨249, true, (109567/250000)⟩⟩, ⟨.polynomial 90, [93, 92, 15], ⟨127, true, (73199/250000)⟩⟩, ⟨.polynomial 51, [10, 19, 8], ⟨289, true, (250613/500000)⟩⟩, ⟨.polynomial 103, [23, 87, 49], ⟨139, true, (38581/100000)⟩⟩, ⟨.polynomial 52, [19, 88, 52], ⟨369, true, (193839/500000)⟩⟩, ⟨.polynomial 53, [83, 51, 11], ⟨189, true, (47837/125000)⟩⟩]
def state42 : List Endpoint := [⟨189, true, (47837/125000)⟩, ⟨369, true, (193839/500000)⟩, ⟨139, true, (38581/100000)⟩, ⟨289, true, (250613/500000)⟩, ⟨127, true, (73199/250000)⟩, ⟨249, true, (109567/250000)⟩, ⟨239, true, (46743/100000)⟩, ⟨78, true, (173807/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 54, [19, 54, 12], ⟨689, true, (408539/1000000)⟩⟩, ⟨.polynomial 55, [109, 59], ⟨28, true, (140149/1000000)⟩⟩, ⟨.polynomial 92, [42, 58], ⟨345, true, (71723/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,9, false⟩, [62, 100, 106, 112, 32, 31, 56], ⟨569, true, (27123/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [86, 100, 42, 113, 20, 103, 57], ⟨567, true, (21963/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,9, true⟩, [50, 26, 108, 42, 54, 56], ⟨69, true, (181211/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [51, 27, 109, 43, 45, 98, 21], ⟨156, true, (91563/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [52, 28, 110, 44, 111, 9, 59], ⟨169, true, (509/3125)⟩⟩]
def state43 : List Endpoint := [⟨169, true, (509/3125)⟩, ⟨156, true, (91563/500000)⟩, ⟨69, true, (181211/1000000)⟩, ⟨567, true, (21963/200000)⟩, ⟨569, true, (27123/250000)⟩, ⟨345, true, (71723/500000)⟩, ⟨28, true, (140149/1000000)⟩, ⟨689, true, (408539/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [88, 9, 2, 45, 51, 102, 38], ⟨468, true, (124951/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,2, true⟩, [89, 99, 60, 20, 92, 91], ⟨27, false, (225891/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [90, 100, 61, 21, 46, 85], ⟨78, false, (499291/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [91, 101, 62, 22, 59, 42, 44], ⟨578, true, (86259/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [89, 25, 63, 118, 48, 106, 47], ⟨378, true, (96601/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [89, 1, 20, 29, 94, 44], ⟨357, false, (317107/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [90, 2, 21, 30, 90], ⟨578, false, (84701/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [4, 34, 117, 118, 31, 63], ⟨56, true, (167157/1000000)⟩⟩]
def state44 : List Endpoint := [⟨56, true, (167157/1000000)⟩, ⟨578, false, (84701/250000)⟩, ⟨357, false, (317107/1000000)⟩, ⟨378, true, (96601/1000000)⟩, ⟨578, true, (86259/500000)⟩, ⟨78, false, (499291/1000000)⟩, ⟨27, false, (225891/500000)⟩, ⟨468, true, (124951/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [5, 35, 118, 119, 97, 2, 47], ⟨356, false, (147447/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,9, true⟩, [6, 36, 119, 120, 97, 26, 52], ⟨369, false, (551469/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [7, 37, 120, 121, 94, 3], ⟨568, false, (612457/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 7,9, true⟩, [8, 38, 121, 122, 29, 31], ⟨679, false, (224049/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [95, 19, 14, 122, 56, 69], ⟨36, true, (24871/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [96, 20, 15, 123, 131, 122, 27], ⟨236, true, (66387/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [97, 34, 73, 29, 132, 123, 28], ⟨237, true, (120833/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [96, 50, 122, 0, 119, 24, 19], ⟨679, true, (5389/40000)⟩⟩]
def state45 : List Endpoint := [⟨679, true, (5389/40000)⟩, ⟨237, true, (120833/500000)⟩, ⟨236, true, (66387/500000)⟩, ⟨36, true, (24871/250000)⟩, ⟨679, false, (224049/1000000)⟩, ⟨568, false, (612457/1000000)⟩, ⟨369, false, (551469/1000000)⟩, ⟨356, false, (147447/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨679, true, (5389/40000)⟩, ⟨237, true, (120833/500000)⟩, ⟨236, true, (66387/500000)⟩, ⟨36, true, (24871/250000)⟩, ⟨679, false, (224049/1000000)⟩, ⟨568, false, (612457/1000000)⟩, ⟨369, false, (551469/1000000)⟩, ⟨356, false, (147447/250000)⟩, ⟨56, true, (167157/1000000)⟩, ⟨378, true, (96601/1000000)⟩, ⟨578, true, (86259/500000)⟩, ⟨78, false, (499291/1000000)⟩, ⟨27, false, (225891/500000)⟩, ⟨468, true, (124951/500000)⟩, ⟨169, true, (509/3125)⟩, ⟨156, true, (91563/500000)⟩, ⟨69, true, (181211/1000000)⟩, ⟨567, true, (21963/200000)⟩, ⟨345, true, (71723/500000)⟩, ⟨28, true, (140149/1000000)⟩, ⟨189, true, (47837/125000)⟩, ⟨289, true, (250613/500000)⟩, ⟨127, true, (73199/250000)⟩, ⟨249, true, (109567/250000)⟩, ⟨78, true, (173807/500000)⟩, ⟨14, true, (330743/1000000)⟩, ⟨789, true, (28587/250000)⟩, ⟨479, true, (16053/125000)⟩, ⟨278, true, (24153/100000)⟩, ⟨57, true, (94539/500000)⟩, ⟨247, true, (10281/62500)⟩, ⟨346, true, (248949/1000000)⟩, ⟨678, true, (80807/500000)⟩, ⟨367, true, (162101/1000000)⟩, ⟨145, true, (175619/1000000)⟩, ⟨279, true, (36337/250000)⟩, ⟨256, true, (109479/1000000)⟩, ⟨357, true, (33133/250000)⟩, ⟨259, true, (135403/1000000)⟩, ⟨59, true, (57311/500000)⟩, ⟨489, true, (131283/1000000)⟩, ⟨358, true, (100999/1000000)⟩, ⟨138, true, (107921/1000000)⟩, ⟨389, true, (21801/200000)⟩, ⟨38, true, (52377/500000)⟩, ⟨456, true, (172811/500000)⟩, ⟨129, true, (345447/1000000)⟩, ⟨39, true, (732427/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (23329/31250)⟩, ⟨235, false, (23329/31250)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨89, false, (109437/125000)⟩, ⟨58, false, (109437/125000)⟩, ⟨49, false, (650311691/781250000)⟩, ⟨48, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨23, false, (1609444381/3906250000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨349, true, (74547939641/343750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 27, 28, 29, 31, 32, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 48, 51, 52, 53, 54, 55, 58, 59, 60, 64, 65, 73, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [55, 72, 22, 30, 38, 73, 70], ⟨579, true, (24379/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [53, 11, 29, 85, 47, 71, 21], ⟨179, true, (88779/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [53, 16, 83, 85, 87, 25], ⟨246, true, (578/3125)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [54, 17, 84, 86, 89, 45, 46], ⟨368, true, (98051/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [11, 21, 37, 41, 51, 43, 20], ⟨79, true, (30577/125000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [11, 5, 80, 38, 23, 50, 78], ⟨457, true, (73963/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 3,5, true⟩, [11, 38, 16, 23, 13, 47], ⟨357, false, (310297/1000000)⟩⟩, ⟨.polynomial 59, [95, 24], ⟨35, true, (141933/200000)⟩⟩]
def state46 : List Endpoint := [⟨35, true, (141933/200000)⟩, ⟨357, false, (310297/1000000)⟩, ⟨457, true, (73963/500000)⟩, ⟨79, true, (30577/125000)⟩, ⟨368, true, (98051/1000000)⟩, ⟨246, true, (578/3125)⟩, ⟨179, true, (88779/500000)⟩, ⟨579, true, (24379/250000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 60, [96, 8], ⟨39, true, (29383/40000)⟩⟩, ⟨.polynomial 61, [97, 26], ⟨58, true, (141933/200000)⟩⟩, ⟨.polynomial 62, [98, 10], ⟨89, true, (29383/40000)⟩⟩, ⟨.polynomial 63, [105, 103, 8], ⟨24, true, (4637/12500)⟩⟩, ⟨.polynomial 64, [106, 20, 48], ⟨25, true, (92409/250000)⟩⟩, ⟨.polynomial 0, [107, 29, 94], ⟨29, true, (367211/1000000)⟩⟩, ⟨.polynomial 1, [17, 106, 45], ⟨34, true, (441433/1000000)⟩⟩, ⟨.polynomial 94, [18, 105, 91], ⟨13, true, (71371/250000)⟩⟩]
def state47 : List Endpoint := [⟨13, true, (71371/250000)⟩, ⟨34, true, (441433/1000000)⟩, ⟨29, true, (367211/1000000)⟩, ⟨25, true, (92409/250000)⟩, ⟨24, true, (4637/12500)⟩, ⟨89, true, (29383/40000)⟩, ⟨58, true, (141933/200000)⟩, ⟨39, true, (29383/40000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 65, [19, 104, 49], ⟨37, true, (70917/200000)⟩⟩, ⟨.polynomial 66, [82, 12, 92], ⟨37, false, (500799/1000000)⟩⟩, ⟨.polynomial 66, [83, 1, 93], ⟨79, false, (39083/100000)⟩⟩, ⟨.polynomial 67, [110, 48, 13], ⟨45, true, (107501/250000)⟩⟩, ⟨.polynomial 69, [112, 107, 33], ⟨48, true, (217951/500000)⟩⟩, ⟨.polynomial 70, [112, 16, 48], ⟨49, true, (11651/25000)⟩⟩, ⟨.polynomial 72, [24, 105, 98], ⟨123, true, (159387/500000)⟩⟩, ⟨.polynomial 73, [24, 58, 98], ⟨239, true, (240007/500000)⟩⟩]
def state48 : List Endpoint := [⟨239, true, (240007/500000)⟩, ⟨123, true, (159387/500000)⟩, ⟨49, true, (11651/25000)⟩, ⟨48, true, (217951/500000)⟩, ⟨45, true, (107501/250000)⟩, ⟨79, false, (39083/100000)⟩, ⟨37, false, (500799/1000000)⟩, ⟨37, true, (70917/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 74, [60, 107, 39], ⟨125, true, (77121/200000)⟩⟩, ⟨.polynomial 76, [108, 106, 39], ⟨129, true, (4361/12500)⟩⟩, ⟨.polynomial 95, [59, 101, 26], ⟨369, true, (194913/500000)⟩⟩, ⟨.polynomial 77, [21, 98, 44], ⟨456, true, (350741/1000000)⟩⟩, ⟨.polynomial 3, [20, 117, 12, 67, 93], ⟨15, true, (117747/1000000)⟩⟩, ⟨.polynomial 96, [21, 117, 32, 58, 11], ⟨56, true, (169347/1000000)⟩⟩, ⟨.polynomial 78, [33, 25, 21, 118, 12], ⟨69, true, (92503/500000)⟩⟩, ⟨.polynomial 79, [75, 0, 22, 118, 91], ⟨36, true, (50083/500000)⟩⟩]
def state49 : List Endpoint := [⟨36, true, (50083/500000)⟩, ⟨69, true, (92503/500000)⟩, ⟨56, true, (169347/1000000)⟩, ⟨15, true, (117747/1000000)⟩, ⟨456, true, (350741/1000000)⟩, ⟨369, true, (194913/500000)⟩, ⟨129, true, (4361/12500)⟩, ⟨125, true, (77121/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 80, [127, 75, 23, 118, 89], ⟨38, true, (10509/100000)⟩⟩, ⟨.polynomial 9, [10, 112, 119, 113, 92], ⟨138, true, (27067/250000)⟩⟩, ⟨.polynomial 11, [26, 107, 73, 52, 98], ⟨359, true, (119479/1000000)⟩⟩, ⟨.polynomial 12, [25, 108, 74, 109, 99], ⟨589, true, (111099/1000000)⟩⟩, ⟨.polynomial 13, [121, 106, 10, 70, 89], ⟨149, true, (75657/500000)⟩⟩, ⟨.polynomial 104, [18, 30, 66, 112, 20], ⟨579, false, (36553/125000)⟩⟩, ⟨.polynomial 15, [5, 112, 28, 117, 101], ⟨358, true, (20241/200000)⟩⟩, ⟨.polynomial 105, [6, 79, 28, 118, 102], ⟨389, true, (109673/1000000)⟩⟩]
def state50 : List Endpoint := [⟨389, true, (109673/1000000)⟩, ⟨358, true, (20241/200000)⟩, ⟨579, false, (36553/125000)⟩, ⟨149, true, (75657/500000)⟩, ⟨589, true, (111099/1000000)⟩, ⟨359, true, (119479/1000000)⟩, ⟨138, true, (27067/250000)⟩, ⟨38, true, (10509/100000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨389, true, (109673/1000000)⟩, ⟨358, true, (20241/200000)⟩, ⟨579, false, (36553/125000)⟩, ⟨149, true, (75657/500000)⟩, ⟨589, true, (111099/1000000)⟩, ⟨359, true, (119479/1000000)⟩, ⟨138, true, (27067/250000)⟩, ⟨38, true, (10509/100000)⟩, ⟨36, true, (50083/500000)⟩, ⟨69, true, (92503/500000)⟩, ⟨56, true, (169347/1000000)⟩, ⟨15, true, (117747/1000000)⟩, ⟨456, true, (350741/1000000)⟩, ⟨369, true, (194913/500000)⟩, ⟨129, true, (4361/12500)⟩, ⟨125, true, (77121/200000)⟩, ⟨239, true, (240007/500000)⟩, ⟨49, true, (11651/25000)⟩, ⟨48, true, (217951/500000)⟩, ⟨45, true, (107501/250000)⟩, ⟨37, false, (500799/1000000)⟩, ⟨37, true, (70917/200000)⟩, ⟨34, true, (441433/1000000)⟩, ⟨29, true, (367211/1000000)⟩, ⟨25, true, (92409/250000)⟩, ⟨24, true, (4637/12500)⟩, ⟨89, true, (29383/40000)⟩, ⟨58, true, (141933/200000)⟩, ⟨39, true, (29383/40000)⟩, ⟨35, true, (141933/200000)⟩, ⟨457, true, (73963/500000)⟩, ⟨79, true, (30577/125000)⟩, ⟨368, true, (98051/1000000)⟩, ⟨179, true, (88779/500000)⟩, ⟨579, true, (24379/250000)⟩, ⟨679, true, (5389/40000)⟩, ⟨237, true, (120833/500000)⟩, ⟨236, true, (66387/500000)⟩, ⟨679, false, (224049/1000000)⟩, ⟨369, false, (551469/1000000)⟩, ⟨356, false, (147447/250000)⟩, ⟨378, true, (96601/1000000)⟩, ⟨578, true, (86259/500000)⟩, ⟨78, false, (499291/1000000)⟩, ⟨27, false, (225891/500000)⟩, ⟨567, true, (21963/200000)⟩, ⟨345, true, (71723/500000)⟩, ⟨28, true, (140149/1000000)⟩, ⟨289, true, (250613/500000)⟩, ⟨249, true, (109567/250000)⟩, ⟨78, true, (173807/500000)⟩, ⟨14, true, (330743/1000000)⟩, ⟨789, true, (28587/250000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (23329/31250)⟩, ⟨235, false, (23329/31250)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨89, false, (109437/125000)⟩, ⟨58, false, (109437/125000)⟩, ⟨49, false, (650311691/781250000)⟩, ⟨48, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨23, false, (1609444381/3906250000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨349, true, (74547939641/343750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 38, 39, 40, 41, 42, 44, 46, 47, 49, 50, 51, 52, 57, 58, 59, 61, 63, 64, 65, 66, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 16, [18, 4, 26, 78, 65], ⟨489, true, (26669/200000)⟩⟩, ⟨.polynomial 17, [29, 75, 94, 6, 56], ⟨59, true, (115111/1000000)⟩⟩, ⟨.polynomial 18, [51, 76, 16, 79, 56], ⟨259, true, (138459/1000000)⟩⟩, ⟨.polynomial 106, [91, 29, 37, 50, 0, 53, 68], ⟨279, true, (29723/200000)⟩⟩, ⟨.polynomial 21, [38, 11, 83, 31, 9, 54, 68], ⟨357, true, (2102/15625)⟩⟩, ⟨.polynomial 97, [78, 33, 46, 98, 11, 36, 69], ⟨137, true, (59271/500000)⟩⟩, ⟨.polynomial 24, [57, 94, 82, 30, 101, 21, 66], ⟨17, true, (146371/1000000)⟩⟩, ⟨.polynomial 25, [36, 92, 12, 105, 5, 44, 76], ⟨256, true, (110201/1000000)⟩⟩]
def state51 : List Endpoint := [⟨256, true, (110201/1000000)⟩, ⟨17, true, (146371/1000000)⟩, ⟨137, true, (59271/500000)⟩, ⟨357, true, (2102/15625)⟩, ⟨279, true, (29723/200000)⟩, ⟨259, true, (138459/1000000)⟩, ⟨59, true, (115111/1000000)⟩, ⟨489, true, (26669/200000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 28, [16, 4, 100, 24, 29, 93, 79], ⟨367, true, (33429/200000)⟩⟩, ⟨.polynomial 99, [103, 5, 101, 23, 2, 94, 80], ⟨167, true, (27049/250000)⟩⟩, ⟨.polynomial 29, [102, 58, 60, 95, 101, 6, 81], ⟨678, true, (167613/1000000)⟩⟩, ⟨.polynomial 100, [29, 24, 10, 19, 28, 43, 75], ⟨346, true, (261541/1000000)⟩⟩, ⟨.polynomial 30, [37, 91, 107, 28, 109, 94, 81], ⟨247, true, (1041/6250)⟩⟩, ⟨.polynomial 101, [23, 92, 58, 41, 105, 18, 52], ⟨57, true, (24373/125000)⟩⟩, ⟨.polynomial 34, [103, 48, 17, 102, 28, 44, 72], ⟨157, true, (4817/31250)⟩⟩, ⟨.polynomial 88, [114, 67, 31, 65, 38, 56, 84], ⟨278, true, (254011/1000000)⟩⟩]
def state52 : List Endpoint := [⟨278, true, (254011/1000000)⟩, ⟨157, true, (4817/31250)⟩, ⟨57, true, (24373/125000)⟩, ⟨247, true, (1041/6250)⟩, ⟨346, true, (261541/1000000)⟩, ⟨678, true, (167613/1000000)⟩, ⟨167, true, (27049/250000)⟩, ⟨367, true, (33429/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 89, [38, 50, 62, 47, 35, 95, 86], ⟨479, true, (134879/1000000)⟩⟩, ⟨.polynomial 37, [18, 48, 44, 96, 24, 51, 87], ⟨789, true, (115327/1000000)⟩⟩, ⟨.polynomial 39, [26, 110, 9], ⟨37, true, (360311/1000000)⟩⟩, ⟨.polynomial 40, [0, 88, 98], ⟨79, false, (24069/62500)⟩⟩, ⟨.polynomial 40, [1, 89, 51], ⟨379, false, (14593/62500)⟩⟩, ⟨.polynomial 41, [116, 14, 97], ⟨14, true, (332371/1000000)⟩⟩, ⟨.polynomial 43, [8, 72, 64], ⟨58, true, (178779/250000)⟩⟩, ⟨.polynomial 44, [115, 114, 12], ⟨78, true, (353613/1000000)⟩⟩]
def state53 : List Endpoint := [⟨78, true, (353613/1000000)⟩, ⟨58, true, (178779/250000)⟩, ⟨14, true, (332371/1000000)⟩, ⟨379, false, (14593/62500)⟩, ⟨79, false, (24069/62500)⟩, ⟨37, true, (360311/1000000)⟩, ⟨789, true, (115327/1000000)⟩, ⟨479, true, (134879/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 46, [60, 20, 103], ⟨239, true, (483281/1000000)⟩⟩, ⟨.polynomial 47, [12, 21, 8], ⟨249, true, (225027/500000)⟩⟩, ⟨.polynomial 90, [113, 112, 16], ⟨127, true, (73549/250000)⟩⟩, ⟨.polynomial 51, [11, 23, 9], ⟨289, true, (517953/1000000)⟩⟩, ⟨.polynomial 103, [22, 107, 61], ⟨139, true, (3891/10000)⟩⟩, ⟨.polynomial 52, [20, 108, 64], ⟨369, true, (39487/100000)⟩⟩, ⟨.polynomial 53, [103, 63, 12], ⟨189, true, (77177/200000)⟩⟩, ⟨.polynomial 54, [20, 66, 13], ⟨689, true, (83533/200000)⟩⟩]
def state54 : List Endpoint := [⟨689, true, (83533/200000)⟩, ⟨189, true, (77177/200000)⟩, ⟨369, true, (39487/100000)⟩, ⟨139, true, (3891/10000)⟩, ⟨289, true, (517953/1000000)⟩, ⟨127, true, (73549/250000)⟩, ⟨249, true, (225027/500000)⟩, ⟨239, true, (483281/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨689, true, (83533/200000)⟩, ⟨189, true, (77177/200000)⟩, ⟨369, true, (39487/100000)⟩, ⟨139, true, (3891/10000)⟩, ⟨289, true, (517953/1000000)⟩, ⟨127, true, (73549/250000)⟩, ⟨249, true, (225027/500000)⟩, ⟨239, true, (483281/1000000)⟩, ⟨78, true, (353613/1000000)⟩, ⟨58, true, (178779/250000)⟩, ⟨14, true, (332371/1000000)⟩, ⟨379, false, (14593/62500)⟩, ⟨79, false, (24069/62500)⟩, ⟨37, true, (360311/1000000)⟩, ⟨789, true, (115327/1000000)⟩, ⟨479, true, (134879/1000000)⟩, ⟨278, true, (254011/1000000)⟩, ⟨157, true, (4817/31250)⟩, ⟨57, true, (24373/125000)⟩, ⟨247, true, (1041/6250)⟩, ⟨346, true, (261541/1000000)⟩, ⟨678, true, (167613/1000000)⟩, ⟨367, true, (33429/200000)⟩, ⟨256, true, (110201/1000000)⟩, ⟨357, true, (2102/15625)⟩, ⟨279, true, (29723/200000)⟩, ⟨259, true, (138459/1000000)⟩, ⟨59, true, (115111/1000000)⟩, ⟨489, true, (26669/200000)⟩, ⟨389, true, (109673/1000000)⟩, ⟨358, true, (20241/200000)⟩, ⟨579, false, (36553/125000)⟩, ⟨589, true, (111099/1000000)⟩, ⟨138, true, (27067/250000)⟩, ⟨38, true, (10509/100000)⟩, ⟨36, true, (50083/500000)⟩, ⟨69, true, (92503/500000)⟩, ⟨15, true, (117747/1000000)⟩, ⟨456, true, (350741/1000000)⟩, ⟨129, true, (4361/12500)⟩, ⟨48, true, (217951/500000)⟩, ⟨37, false, (500799/1000000)⟩, ⟨39, true, (29383/40000)⟩, ⟨79, true, (30577/125000)⟩, ⟨179, true, (88779/500000)⟩, ⟨579, true, (24379/250000)⟩, ⟨679, false, (224049/1000000)⟩, ⟨356, false, (147447/250000)⟩, ⟨78, false, (499291/1000000)⟩, ⟨27, false, (225891/500000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (23329/31250)⟩, ⟨235, false, (23329/31250)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨89, false, (109437/125000)⟩, ⟨58, false, (109437/125000)⟩, ⟨49, false, (650311691/781250000)⟩, ⟨48, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨23, false, (1609444381/3906250000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨349, true, (74547939641/343750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 27, 28, 29, 30, 31, 32, 33, 34, 36, 38, 39, 40, 41, 43, 44, 46, 50, 52, 60, 63, 65, 66, 70, 72, 75, 76, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 55, [94, 48], ⟨28, true, (142829/1000000)⟩⟩, ⟨.polynomial 107, [47, 32], ⟨569, false, (4902/15625)⟩⟩, ⟨.polynomial 92, [40, 49], ⟨345, true, (148529/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,9, false⟩, [52, 86, 92, 98, 30, 29, 48], ⟨569, true, (54783/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [72, 86, 40, 99, 22, 89, 49], ⟨567, true, (6931/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,9, true⟩, [46, 27, 94, 40, 47, 48], ⟨69, true, (185339/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [47, 28, 95, 41, 43, 84, 23], ⟨156, true, (92473/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [48, 29, 96, 42, 97, 10, 51], ⟨169, true, (164899/1000000)⟩⟩]
def state55 : List Endpoint := [⟨169, true, (164899/1000000)⟩, ⟨156, true, (92473/500000)⟩, ⟨69, true, (185339/1000000)⟩, ⟨567, true, (6931/62500)⟩, ⟨569, true, (54783/500000)⟩, ⟨345, true, (148529/1000000)⟩, ⟨569, false, (4902/15625)⟩, ⟨28, true, (142829/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [74, 10, 2, 43, 48, 88, 36], ⟨468, true, (259317/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,2, true⟩, [75, 85, 52, 22, 78, 77], ⟨27, false, (225393/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [76, 86, 53, 23, 44, 71], ⟨78, false, (492287/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [77, 87, 54, 24, 20, 41, 43], ⟨578, true, (86777/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [75, 27, 55, 104, 46, 92, 41], ⟨378, true, (96821/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [75, 1, 21, 31, 80, 43], ⟨357, false, (30447/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [76, 2, 22, 32, 76], ⟨578, false, (326899/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [4, 36, 103, 104, 33, 24], ⟨56, true, (17193/100000)⟩⟩]
def state56 : List Endpoint := [⟨56, true, (17193/100000)⟩, ⟨578, false, (326899/1000000)⟩, ⟨357, false, (30447/100000)⟩, ⟨378, true, (96821/1000000)⟩, ⟨578, true, (86777/500000)⟩, ⟨78, false, (492287/1000000)⟩, ⟨27, false, (225393/500000)⟩, ⟨468, true, (259317/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [5, 37, 104, 105, 83, 2, 46], ⟨356, false, (583293/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,9, true⟩, [6, 38, 105, 106, 83, 28, 46], ⟨369, false, (545029/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [7, 39, 106, 107, 80, 3], ⟨568, false, (121293/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 7,9, true⟩, [8, 40, 107, 108, 31, 33], ⟨679, false, (108907/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [81, 20, 14, 108, 54, 62], ⟨36, true, (100277/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [82, 21, 15, 109, 117, 108, 28], ⟨236, true, (134457/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [83, 36, 65, 30, 118, 109, 29], ⟨237, true, (125317/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [82, 47, 108, 0, 105, 25, 19], ⟨679, true, (136167/1000000)⟩⟩]
def state57 : List Endpoint := [⟨679, true, (136167/1000000)⟩, ⟨237, true, (125317/500000)⟩, ⟨236, true, (134457/1000000)⟩, ⟨36, true, (100277/1000000)⟩, ⟨679, false, (108907/500000)⟩, ⟨568, false, (121293/200000)⟩, ⟨369, false, (545029/1000000)⟩, ⟨356, false, (583293/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [80, 97, 29, 43, 50, 98, 95], ⟨579, true, (97841/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [79, 13, 41, 110, 64, 96, 26], ⟨179, true, (89471/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [79, 18, 108, 110, 112, 32], ⟨246, true, (93443/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [80, 19, 109, 111, 114, 60, 56], ⟨368, true, (98217/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [11, 23, 50, 52, 70, 55, 22], ⟨79, true, (6227/25000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [11, 5, 105, 51, 26, 67, 103], ⟨457, true, (37713/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 3,5, true⟩, [11, 51, 18, 25, 13, 60], ⟨357, false, (7423/25000)⟩⟩, ⟨.polynomial 59, [120, 26], ⟨35, true, (355373/500000)⟩⟩]
def state58 : List Endpoint := [⟨35, true, (355373/500000)⟩, ⟨357, false, (7423/25000)⟩, ⟨457, true, (37713/250000)⟩, ⟨79, true, (6227/25000)⟩, ⟨368, true, (98217/1000000)⟩, ⟨246, true, (93443/500000)⟩, ⟨179, true, (89471/500000)⟩, ⟨579, true, (97841/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨35, true, (355373/500000)⟩, ⟨357, false, (7423/25000)⟩, ⟨457, true, (37713/250000)⟩, ⟨79, true, (6227/25000)⟩, ⟨368, true, (98217/1000000)⟩, ⟨246, true, (93443/500000)⟩, ⟨179, true, (89471/500000)⟩, ⟨579, true, (97841/1000000)⟩, ⟨679, true, (136167/1000000)⟩, ⟨237, true, (125317/500000)⟩, ⟨236, true, (134457/1000000)⟩, ⟨36, true, (100277/1000000)⟩, ⟨679, false, (108907/500000)⟩, ⟨369, false, (545029/1000000)⟩, ⟨356, false, (583293/1000000)⟩, ⟨56, true, (17193/100000)⟩, ⟨378, true, (96821/1000000)⟩, ⟨578, true, (86777/500000)⟩, ⟨78, false, (492287/1000000)⟩, ⟨27, false, (225393/500000)⟩, ⟨468, true, (259317/1000000)⟩, ⟨169, true, (164899/1000000)⟩, ⟨156, true, (92473/500000)⟩, ⟨69, true, (185339/1000000)⟩, ⟨567, true, (6931/62500)⟩, ⟨345, true, (148529/1000000)⟩, ⟨569, false, (4902/15625)⟩, ⟨28, true, (142829/1000000)⟩, ⟨289, true, (517953/1000000)⟩, ⟨249, true, (225027/500000)⟩, ⟨78, true, (353613/1000000)⟩, ⟨14, true, (332371/1000000)⟩, ⟨789, true, (115327/1000000)⟩, ⟨479, true, (134879/1000000)⟩, ⟨57, true, (24373/125000)⟩, ⟨346, true, (261541/1000000)⟩, ⟨367, true, (33429/200000)⟩, ⟨256, true, (110201/1000000)⟩, ⟨279, true, (29723/200000)⟩, ⟨59, true, (115111/1000000)⟩, ⟨489, true, (26669/200000)⟩, ⟨389, true, (109673/1000000)⟩, ⟨38, true, (10509/100000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (23329/31250)⟩, ⟨235, false, (23329/31250)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨89, false, (109437/125000)⟩, ⟨58, false, (109437/125000)⟩, ⟨48, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨23, false, (1609444381/3906250000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨349, true, (74547939641/343750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 36, 38, 40, 42, 46, 47, 50, 52, 54, 55, 57, 59, 60, 61, 66, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 60, [81, 8], ⟨39, true, (736017/1000000)⟩⟩, ⟨.polynomial 62, [82, 9], ⟨89, true, (736017/1000000)⟩⟩, ⟨.polynomial 63, [89, 87, 7], ⟨24, true, (186443/500000)⟩⟩, ⟨.polynomial 64, [90, 18, 40], ⟨25, true, (375131/1000000)⟩⟩, ⟨.polynomial 0, [91, 27, 78], ⟨29, true, (371339/1000000)⟩⟩, ⟨.polynomial 1, [16, 90, 40], ⟨34, true, (227409/500000)⟩⟩, ⟨.polynomial 94, [17, 89, 75], ⟨13, true, (286277/1000000)⟩⟩, ⟨.polynomial 65, [18, 88, 43], ⟨37, true, (180211/500000)⟩⟩]
def state59 : List Endpoint := [⟨37, true, (180211/500000)⟩, ⟨13, true, (286277/1000000)⟩, ⟨34, true, (227409/500000)⟩, ⟨29, true, (371339/1000000)⟩, ⟨25, true, (375131/1000000)⟩, ⟨24, true, (186443/500000)⟩, ⟨89, true, (736017/1000000)⟩, ⟨39, true, (736017/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 66, [66, 11, 76], ⟨37, false, (99267/200000)⟩⟩, ⟨.polynomial 66, [67, 1, 77], ⟨79, false, (384993/1000000)⟩⟩, ⟨.polynomial 67, [94, 44, 12], ⟨45, true, (109709/250000)⟩⟩, ⟨.polynomial 69, [96, 91, 31], ⟨48, true, (445317/1000000)⟩⟩, ⟨.polynomial 70, [96, 15, 45], ⟨49, true, (476959/1000000)⟩⟩, ⟨.polynomial 108, [47, 43, 30], ⟨58, true, (722151/1000000)⟩⟩, ⟨.polynomial 72, [24, 90, 83], ⟨123, true, (320457/1000000)⟩⟩, ⟨.polynomial 73, [24, 53, 83], ⟨239, true, (492249/1000000)⟩⟩]
def state60 : List Endpoint := [⟨239, true, (492249/1000000)⟩, ⟨123, true, (320457/1000000)⟩, ⟨58, true, (722151/1000000)⟩, ⟨49, true, (476959/1000000)⟩, ⟨48, true, (445317/1000000)⟩, ⟨45, true, (109709/250000)⟩, ⟨79, false, (384993/1000000)⟩, ⟨37, false, (99267/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 74, [53, 92, 38], ⟨125, true, (388147/1000000)⟩⟩, ⟨.polynomial 76, [93, 91, 38], ⟨129, true, (350899/1000000)⟩⟩, ⟨.polynomial 95, [54, 86, 26], ⟨369, true, (49539/125000)⟩⟩, ⟨.polynomial 77, [21, 83, 43], ⟨456, true, (88687/250000)⟩⟩, ⟨.polynomial 109, [84, 53, 28], ⟨469, true, (182023/500000)⟩⟩, ⟨.polynomial 3, [21, 103, 14, 60, 79], ⟨15, true, (118143/1000000)⟩⟩, ⟨.polynomial 78, [33, 25, 21, 103, 13], ⟨69, true, (23529/125000)⟩⟩, ⟨.polynomial 79, [65, 0, 22, 103, 77], ⟨36, true, (50389/500000)⟩⟩]
def state61 : List Endpoint := [⟨36, true, (50389/500000)⟩, ⟨69, true, (23529/125000)⟩, ⟨15, true, (118143/1000000)⟩, ⟨469, true, (182023/500000)⟩, ⟨456, true, (88687/250000)⟩, ⟨369, true, (49539/125000)⟩, ⟨129, true, (350899/1000000)⟩, ⟨125, true, (388147/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 110, [58, 104, 10, 105, 42], ⟨56, true, (173259/1000000)⟩⟩, ⟨.polynomial 80, [113, 66, 24, 104, 76], ⟨38, true, (105353/1000000)⟩⟩, ⟨.polynomial 9, [11, 98, 105, 99, 79], ⟨138, true, (27127/250000)⟩⟩, ⟨.polynomial 11, [27, 93, 66, 52, 84], ⟨359, true, (60287/500000)⟩⟩, ⟨.polynomial 12, [14, 94, 67, 95, 85], ⟨589, true, (7053/62500)⟩⟩, ⟨.polynomial 104, [21, 36, 63, 97, 19], ⟨357, true, (138697/1000000)⟩⟩, ⟨.polynomial 104, [20, 31, 64, 98, 22], ⟨579, false, (5337/20000)⟩⟩, ⟨.polynomial 15, [5, 98, 17, 103, 87], ⟨358, true, (25697/250000)⟩⟩]
def state62 : List Endpoint := [⟨358, true, (25697/250000)⟩, ⟨579, false, (5337/20000)⟩, ⟨357, true, (138697/1000000)⟩, ⟨589, true, (7053/62500)⟩, ⟨359, true, (60287/500000)⟩, ⟨138, true, (27127/250000)⟩, ⟨38, true, (105353/1000000)⟩, ⟨56, true, (173259/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 105, [6, 72, 30, 104, 88], ⟨389, true, (27547/250000)⟩⟩, ⟨.polynomial 16, [21, 4, 31, 100, 88], ⟨489, true, (135583/1000000)⟩⟩, ⟨.polynomial 17, [33, 97, 116, 6, 79], ⟨59, true, (115453/1000000)⟩⟩, ⟨.polynomial 18, [64, 98, 17, 101, 79], ⟨259, true, (140887/1000000)⟩⟩, ⟨.polynomial 111, [102, 57, 15, 99, 62], ⟨149, true, (156797/1000000)⟩⟩, ⟨.polynomial 106, [114, 35, 44, 64, 1, 67, 92], ⟨279, true, (151049/1000000)⟩⟩, ⟨.polynomial 97, [100, 37, 54, 120, 11, 41, 92], ⟨137, true, (119339/1000000)⟩⟩, ⟨.polynomial 24, [70, 116, 104, 35, 123, 22, 89], ⟨17, true, (73837/500000)⟩⟩]
def state63 : List Endpoint := [⟨17, true, (73837/500000)⟩, ⟨137, true, (119339/1000000)⟩, ⟨279, true, (151049/1000000)⟩, ⟨149, true, (156797/1000000)⟩, ⟨259, true, (140887/1000000)⟩, ⟨59, true, (115453/1000000)⟩, ⟨489, true, (135583/1000000)⟩, ⟨389, true, (27547/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 25, [40, 114, 12, 127, 5, 50, 98], ⟨256, true, (13841/125000)⟩⟩, ⟨.polynomial 28, [17, 3, 122, 25, 33, 115, 101], ⟨367, true, (170789/1000000)⟩⟩, ⟨.polynomial 99, [125, 4, 123, 24, 2, 116, 102], ⟨167, true, (109163/1000000)⟩⟩, ⟨.polynomial 29, [124, 71, 73, 117, 123, 5, 103], ⟨678, true, (171841/1000000)⟩⟩, ⟨.polynomial 100, [32, 25, 10, 20, 31, 48, 98], ⟨346, true, (33837/125000)⟩⟩, ⟨.polynomial 30, [42, 113, 129, 29, 131, 116, 103], ⟨247, true, (16813/100000)⟩⟩, ⟨.polynomial 101, [21, 114, 70, 45, 127, 18, 59], ⟨57, true, (199893/1000000)⟩⟩, ⟨.polynomial 34, [125, 54, 10, 124, 29, 49, 95], ⟨157, true, (156527/1000000)⟩⟩]
def state64 : List Endpoint := [⟨157, true, (156527/1000000)⟩, ⟨57, true, (199893/1000000)⟩, ⟨247, true, (16813/100000)⟩, ⟨346, true, (33837/125000)⟩, ⟨678, true, (171841/1000000)⟩, ⟨167, true, (109163/1000000)⟩, ⟨367, true, (170789/1000000)⟩, ⟨256, true, (13841/125000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨157, true, (156527/1000000)⟩, ⟨57, true, (199893/1000000)⟩, ⟨247, true, (16813/100000)⟩, ⟨346, true, (33837/125000)⟩, ⟨678, true, (171841/1000000)⟩, ⟨167, true, (109163/1000000)⟩, ⟨367, true, (170789/1000000)⟩, ⟨256, true, (13841/125000)⟩, ⟨17, true, (73837/500000)⟩, ⟨137, true, (119339/1000000)⟩, ⟨279, true, (151049/1000000)⟩, ⟨259, true, (140887/1000000)⟩, ⟨59, true, (115453/1000000)⟩, ⟨489, true, (135583/1000000)⟩, ⟨389, true, (27547/250000)⟩, ⟨358, true, (25697/250000)⟩, ⟨579, false, (5337/20000)⟩, ⟨357, true, (138697/1000000)⟩, ⟨589, true, (7053/62500)⟩, ⟨138, true, (27127/250000)⟩, ⟨38, true, (105353/1000000)⟩, ⟨36, true, (50389/500000)⟩, ⟨69, true, (23529/125000)⟩, ⟨15, true, (118143/1000000)⟩, ⟨456, true, (88687/250000)⟩, ⟨129, true, (350899/1000000)⟩, ⟨239, true, (492249/1000000)⟩, ⟨58, true, (722151/1000000)⟩, ⟨48, true, (445317/1000000)⟩, ⟨45, true, (109709/250000)⟩, ⟨37, false, (99267/200000)⟩, ⟨34, true, (227409/500000)⟩, ⟨29, true, (371339/1000000)⟩, ⟨39, true, (736017/1000000)⟩, ⟨457, true, (37713/250000)⟩, ⟨79, true, (6227/25000)⟩, ⟨179, true, (89471/500000)⟩, ⟨579, true, (97841/1000000)⟩, ⟨679, true, (136167/1000000)⟩, ⟨237, true, (125317/500000)⟩, ⟨679, false, (108907/500000)⟩, ⟨356, false, (583293/1000000)⟩, ⟨378, true, (96821/1000000)⟩, ⟨578, true, (86777/500000)⟩, ⟨78, false, (492287/1000000)⟩, ⟨27, false, (225393/500000)⟩, ⟨345, true, (148529/1000000)⟩, ⟨78, true, (353613/1000000)⟩, ⟨789, true, (115327/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (23329/31250)⟩, ⟨235, false, (23329/31250)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨89, false, (109437/125000)⟩, ⟨58, false, (109437/125000)⟩, ⟨48, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨23, false, (1609444381/3906250000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨349, true, (74547939641/343750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 28, 30, 32, 34, 36, 37, 39, 42, 43, 47, 50, 51, 54, 55, 56, 57, 60, 62, 64, 65, 66, 67, 73, 78, 80, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 88, [94, 48, 26, 47, 32, 42, 64], ⟨278, true, (263287/1000000)⟩⟩, ⟨.polynomial 89, [32, 38, 47, 36, 30, 75, 66], ⟨479, true, (139653/1000000)⟩⟩, ⟨.polynomial 37, [17, 37, 29, 76, 22, 39, 67], ⟨789, true, (14711/125000)⟩⟩, ⟨.polynomial 39, [24, 90, 9], ⟨37, true, (364567/1000000)⟩⟩, ⟨.polynomial 40, [0, 68, 78], ⟨79, false, (23803/62500)⟩⟩, ⟨.polynomial 40, [1, 69, 40], ⟨379, false, (3512/15625)⟩⟩, ⟨.polynomial 41, [96, 14, 77], ⟨14, true, (166837/500000)⟩⟩, ⟨.polynomial 43, [8, 54, 50], ⟨58, true, (36353/50000)⟩⟩]
def state65 : List Endpoint := [⟨58, true, (36353/50000)⟩, ⟨14, true, (166837/500000)⟩, ⟨379, false, (3512/15625)⟩, ⟨79, false, (23803/62500)⟩, ⟨37, true, (364567/1000000)⟩, ⟨789, true, (14711/125000)⟩, ⟨479, true, (139653/1000000)⟩, ⟨278, true, (263287/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 44, [95, 94, 12], ⟨78, true, (357841/1000000)⟩⟩, ⟨.polynomial 46, [48, 19, 83], ⟨239, true, (494683/1000000)⟩⟩, ⟨.polynomial 47, [12, 20, 8], ⟨249, true, (28677/62500)⟩⟩, ⟨.polynomial 90, [93, 92, 16], ⟨127, true, (295163/1000000)⟩⟩, ⟨.polynomial 51, [11, 22, 9], ⟨289, true, (66503/125000)⟩⟩, ⟨.polynomial 103, [22, 87, 49], ⟨139, true, (391281/1000000)⟩⟩, ⟨.polynomial 52, [20, 88, 52], ⟨369, true, (99989/250000)⟩⟩, ⟨.polynomial 53, [83, 51, 12], ⟨189, true, (38963/100000)⟩⟩]
def state66 : List Endpoint := [⟨189, true, (38963/100000)⟩, ⟨369, true, (99989/250000)⟩, ⟨139, true, (391281/1000000)⟩, ⟨289, true, (66503/125000)⟩, ⟨127, true, (295163/1000000)⟩, ⟨249, true, (28677/62500)⟩, ⟨239, true, (494683/1000000)⟩, ⟨78, true, (357841/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 54, [20, 54, 13], ⟨689, true, (13303/31250)⟩⟩, ⟨.polynomial 55, [109, 61], ⟨28, true, (144739/1000000)⟩⟩, ⟨.polynomial 107, [58, 34], ⟨569, false, (147341/500000)⟩⟩, ⟨.polynomial 92, [43, 60], ⟨345, true, (76239/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,9, false⟩, [65, 101, 107, 113, 32, 31, 57], ⟨569, true, (22071/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [87, 101, 43, 114, 22, 104, 58], ⟨567, true, (4471/40000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,9, true⟩, [52, 28, 109, 43, 55, 57], ⟨69, true, (47121/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [53, 29, 110, 44, 46, 99, 23], ⟨156, true, (186321/1000000)⟩⟩]
def state67 : List Endpoint := [⟨156, true, (186321/1000000)⟩, ⟨69, true, (47121/250000)⟩, ⟨567, true, (4471/40000)⟩, ⟨569, true, (22071/200000)⟩, ⟨345, true, (76239/500000)⟩, ⟨569, false, (147341/500000)⟩, ⟨28, true, (144739/1000000)⟩, ⟨689, true, (13303/31250)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [54, 30, 111, 45, 112, 10, 60], ⟨169, true, (166339/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [89, 10, 2, 46, 53, 103, 38], ⟨468, true, (266187/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,2, true⟩, [90, 100, 61, 22, 93, 92], ⟨27, false, (450033/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [91, 101, 62, 23, 47, 87], ⟨78, false, (121747/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [92, 102, 63, 24, 20, 43, 46], ⟨578, true, (22051/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [92, 63, 30, 119, 49, 107, 44], ⟨378, true, (97019/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [91, 1, 21, 31, 95, 45], ⟨357, false, (294401/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [92, 2, 22, 32, 92], ⟨578, false, (158881/500000)⟩⟩]
def state68 : List Endpoint := [⟨578, false, (158881/500000)⟩, ⟨357, false, (294401/1000000)⟩, ⟨378, true, (97019/1000000)⟩, ⟨578, true, (22051/125000)⟩, ⟨78, false, (121747/250000)⟩, ⟨27, false, (450033/1000000)⟩, ⟨468, true, (266187/1000000)⟩, ⟨169, true, (166339/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [4, 36, 118, 119, 33, 24], ⟨56, true, (8851/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [5, 37, 119, 120, 98, 2, 48], ⟨356, false, (115577/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,9, true⟩, [6, 38, 120, 121, 98, 28, 48], ⟨369, false, (540073/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [7, 39, 121, 122, 96, 3], ⟨568, false, (601793/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 7,9, true⟩, [8, 40, 122, 123, 31, 33], ⟨679, false, (212913/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [97, 20, 14, 123, 57, 70], ⟨36, true, (20173/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [98, 21, 15, 124, 132, 123, 28], ⟨236, true, (33917/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [99, 36, 74, 30, 133, 124, 29], ⟨237, true, (257179/1000000)⟩⟩]
def state69 : List Endpoint := [⟨237, true, (257179/1000000)⟩, ⟨236, true, (33917/250000)⟩, ⟨36, true, (20173/200000)⟩, ⟨679, false, (212913/1000000)⟩, ⟨568, false, (601793/1000000)⟩, ⟨369, false, (540073/1000000)⟩, ⟨356, false, (115577/200000)⟩, ⟨56, true, (8851/50000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨237, true, (257179/1000000)⟩, ⟨236, true, (33917/250000)⟩, ⟨36, true, (20173/200000)⟩, ⟨679, false, (212913/1000000)⟩, ⟨568, false, (601793/1000000)⟩, ⟨369, false, (540073/1000000)⟩, ⟨356, false, (115577/200000)⟩, ⟨56, true, (8851/50000)⟩, ⟨378, true, (97019/1000000)⟩, ⟨578, true, (22051/125000)⟩, ⟨78, false, (121747/250000)⟩, ⟨27, false, (450033/1000000)⟩, ⟨468, true, (266187/1000000)⟩, ⟨169, true, (166339/1000000)⟩, ⟨156, true, (186321/1000000)⟩, ⟨69, true, (47121/250000)⟩, ⟨567, true, (4471/40000)⟩, ⟨569, true, (22071/200000)⟩, ⟨345, true, (76239/500000)⟩, ⟨569, false, (147341/500000)⟩, ⟨28, true, (144739/1000000)⟩, ⟨189, true, (38963/100000)⟩, ⟨369, true, (99989/250000)⟩, ⟨289, true, (66503/125000)⟩, ⟨127, true, (295163/1000000)⟩, ⟨249, true, (28677/62500)⟩, ⟨78, true, (357841/1000000)⟩, ⟨14, true, (166837/500000)⟩, ⟨789, true, (14711/125000)⟩, ⟨479, true, (139653/1000000)⟩, ⟨278, true, (263287/1000000)⟩, ⟨57, true, (199893/1000000)⟩, ⟨247, true, (16813/100000)⟩, ⟨346, true, (33837/125000)⟩, ⟨678, true, (171841/1000000)⟩, ⟨367, true, (170789/1000000)⟩, ⟨256, true, (13841/125000)⟩, ⟨17, true, (73837/500000)⟩, ⟨279, true, (151049/1000000)⟩, ⟨259, true, (140887/1000000)⟩, ⟨59, true, (115453/1000000)⟩, ⟨489, true, (135583/1000000)⟩, ⟨389, true, (27547/250000)⟩, ⟨358, true, (25697/250000)⟩, ⟨357, true, (138697/1000000)⟩, ⟨138, true, (27127/250000)⟩, ⟨38, true, (105353/1000000)⟩, ⟨456, true, (88687/250000)⟩, ⟨129, true, (350899/1000000)⟩, ⟨39, true, (736017/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (23329/31250)⟩, ⟨235, false, (23329/31250)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨89, false, (109437/125000)⟩, ⟨58, false, (109437/125000)⟩, ⟨48, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨23, false, (1609444381/3906250000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨349, true, (74547939641/343750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 29, 31, 33, 37, 38, 39, 41, 42, 43, 44, 46, 47, 48, 50, 51, 52, 53, 54, 55, 57, 59, 60, 64, 65, 73, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [59, 44, 84, 0, 81, 22, 17], ⟨679, true, (68609/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [57, 73, 25, 33, 40, 74, 71], ⟨579, true, (981/10000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [56, 11, 32, 86, 50, 72, 23], ⟨179, true, (180663/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [56, 16, 84, 86, 88, 28], ⟨246, true, (1177/6250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [57, 17, 85, 87, 90, 49, 46], ⟨368, true, (98341/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [11, 21, 40, 49, 54, 45, 20], ⟨79, true, (253011/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [11, 5, 81, 41, 24, 53, 79], ⟨457, true, (4787/31250)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 3,5, true⟩, [11, 41, 16, 23, 13, 50], ⟨357, false, (57289/200000)⟩⟩]
def state70 : List Endpoint := [⟨357, false, (57289/200000)⟩, ⟨457, true, (4787/31250)⟩, ⟨79, true, (253011/1000000)⟩, ⟨368, true, (98341/1000000)⟩, ⟨246, true, (1177/6250)⟩, ⟨179, true, (180663/1000000)⟩, ⟨579, true, (981/10000)⟩, ⟨679, true, (68609/500000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 59, [96, 24], ⟨35, true, (5693/8000)⟩⟩, ⟨.polynomial 60, [97, 8], ⟨39, true, (184267/250000)⟩⟩, ⟨.polynomial 62, [98, 9], ⟨89, true, (184267/250000)⟩⟩, ⟨.polynomial 63, [105, 103, 7], ⟨24, true, (4679/12500)⟩⟩, ⟨.polynomial 64, [106, 19, 48], ⟨25, true, (95187/250000)⟩⟩, ⟨.polynomial 0, [107, 28, 94], ⟨29, true, (93621/250000)⟩⟩, ⟨.polynomial 1, [16, 106, 47], ⟨34, true, (464561/1000000)⟩⟩, ⟨.polynomial 94, [17, 105, 91], ⟨13, true, (57373/200000)⟩⟩]
def state71 : List Endpoint := [⟨13, true, (57373/200000)⟩, ⟨34, true, (464561/1000000)⟩, ⟨29, true, (93621/250000)⟩, ⟨25, true, (95187/250000)⟩, ⟨24, true, (4679/12500)⟩, ⟨89, true, (184267/250000)⟩, ⟨39, true, (184267/250000)⟩, ⟨35, true, (5693/8000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 65, [18, 104, 51], ⟨37, true, (182327/500000)⟩⟩, ⟨.polynomial 66, [82, 11, 92], ⟨37, false, (123101/250000)⟩⟩, ⟨.polynomial 66, [83, 1, 93], ⟨79, false, (380761/1000000)⟩⟩, ⟨.polynomial 67, [110, 50, 12], ⟨45, true, (446077/1000000)⟩⟩, ⟨.polynomial 69, [112, 107, 32], ⟨48, true, (452187/1000000)⟩⟩, ⟨.polynomial 108, [52, 47, 30], ⟨58, true, (367071/500000)⟩⟩, ⟨.polynomial 72, [23, 105, 98], ⟨123, true, (80417/250000)⟩⟩, ⟨.polynomial 73, [23, 61, 98], ⟨239, true, (125307/250000)⟩⟩]
def state72 : List Endpoint := [⟨239, true, (125307/250000)⟩, ⟨123, true, (80417/250000)⟩, ⟨58, true, (367071/500000)⟩, ⟨48, true, (452187/1000000)⟩, ⟨45, true, (446077/1000000)⟩, ⟨79, false, (380761/1000000)⟩, ⟨37, false, (123101/250000)⟩, ⟨37, true, (182327/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 74, [60, 107, 38], ⟨125, true, (390049/1000000)⟩⟩, ⟨.polynomial 76, [108, 106, 38], ⟨129, true, (352339/1000000)⟩⟩, ⟨.polynomial 112, [70, 61, 42], ⟨356, true, (421261/1000000)⟩⟩, ⟨.polynomial 77, [20, 98, 43], ⟨456, true, (357959/1000000)⟩⟩, ⟨.polynomial 109, [99, 57, 27], ⟨469, true, (369871/1000000)⟩⟩, ⟨.polynomial 3, [20, 118, 13, 69, 94], ⟨15, true, (59219/500000)⟩⟩, ⟨.polynomial 78, [32, 24, 20, 118, 12], ⟨69, true, (47759/250000)⟩⟩, ⟨.polynomial 79, [77, 0, 21, 118, 92], ⟨36, true, (101283/1000000)⟩⟩]
def state73 : List Endpoint := [⟨36, true, (101283/1000000)⟩, ⟨69, true, (47759/250000)⟩, ⟨15, true, (59219/500000)⟩, ⟨469, true, (369871/1000000)⟩, ⟨456, true, (357959/1000000)⟩, ⟨356, true, (421261/1000000)⟩, ⟨129, true, (352339/1000000)⟩, ⟨125, true, (390049/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 110, [63, 119, 10, 120, 42], ⟨56, true, (44593/250000)⟩⟩, ⟨.polynomial 80, [128, 75, 23, 119, 91], ⟨38, true, (26387/250000)⟩⟩, ⟨.polynomial 9, [11, 113, 120, 114, 94], ⟨138, true, (108681/1000000)⟩⟩, ⟨.polynomial 11, [26, 108, 75, 53, 99], ⟨359, true, (121427/1000000)⟩⟩, ⟨.polynomial 12, [14, 109, 76, 110, 100], ⟨589, true, (11451/100000)⟩⟩, ⟨.polynomial 104, [20, 35, 68, 112, 18], ⟨357, true, (142773/1000000)⟩⟩, ⟨.polynomial 104, [19, 30, 69, 113, 21], ⟨579, false, (124059/500000)⟩⟩, ⟨.polynomial 15, [5, 113, 17, 118, 102], ⟨358, true, (52151/500000)⟩⟩]
def state74 : List Endpoint := [⟨358, true, (52151/500000)⟩, ⟨579, false, (124059/500000)⟩, ⟨357, true, (142773/1000000)⟩, ⟨589, true, (11451/100000)⟩, ⟨359, true, (121427/1000000)⟩, ⟨138, true, (108681/1000000)⟩, ⟨38, true, (26387/250000)⟩, ⟨56, true, (44593/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨358, true, (52151/500000)⟩, ⟨579, false, (124059/500000)⟩, ⟨357, true, (142773/1000000)⟩, ⟨589, true, (11451/100000)⟩, ⟨359, true, (121427/1000000)⟩, ⟨138, true, (108681/1000000)⟩, ⟨38, true, (26387/250000)⟩, ⟨56, true, (44593/250000)⟩, ⟨36, true, (101283/1000000)⟩, ⟨69, true, (47759/250000)⟩, ⟨15, true, (59219/500000)⟩, ⟨469, true, (369871/1000000)⟩, ⟨456, true, (357959/1000000)⟩, ⟨356, true, (421261/1000000)⟩, ⟨129, true, (352339/1000000)⟩, ⟨125, true, (390049/1000000)⟩, ⟨239, true, (125307/250000)⟩, ⟨58, true, (367071/500000)⟩, ⟨48, true, (452187/1000000)⟩, ⟨45, true, (446077/1000000)⟩, ⟨37, false, (123101/250000)⟩, ⟨37, true, (182327/500000)⟩, ⟨34, true, (464561/1000000)⟩, ⟨29, true, (93621/250000)⟩, ⟨25, true, (95187/250000)⟩, ⟨24, true, (4679/12500)⟩, ⟨89, true, (184267/250000)⟩, ⟨39, true, (184267/250000)⟩, ⟨457, true, (4787/31250)⟩, ⟨79, true, (253011/1000000)⟩, ⟨368, true, (98341/1000000)⟩, ⟨179, true, (180663/1000000)⟩, ⟨579, true, (981/10000)⟩, ⟨679, true, (68609/500000)⟩, ⟨237, true, (257179/1000000)⟩, ⟨679, false, (212913/1000000)⟩, ⟨369, false, (540073/1000000)⟩, ⟨356, false, (115577/200000)⟩, ⟨378, true, (97019/1000000)⟩, ⟨578, true, (22051/125000)⟩, ⟨78, false, (121747/250000)⟩, ⟨27, false, (450033/1000000)⟩, ⟨169, true, (166339/1000000)⟩, ⟨567, true, (4471/40000)⟩, ⟨569, true, (22071/200000)⟩, ⟨345, true, (76239/500000)⟩, ⟨569, false, (147341/500000)⟩, ⟨28, true, (144739/1000000)⟩, ⟨289, true, (66503/125000)⟩, ⟨249, true, (28677/62500)⟩, ⟨78, true, (357841/1000000)⟩, ⟨14, true, (166837/500000)⟩, ⟨789, true, (14711/125000)⟩, ⟨17, true, (73837/500000)⟩, ⟨489, true, (135583/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (23329/31250)⟩, ⟨235, false, (23329/31250)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨89, false, (109437/125000)⟩, ⟨58, false, (109437/125000)⟩, ⟨48, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨23, false, (1609444381/3906250000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨349, true, (74547939641/343750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 25, 26, 27, 28, 29, 30, 33, 34, 35, 37, 38, 39, 40, 43, 45, 46, 48, 49, 50, 51, 53, 56, 57, 58, 59, 60, 63, 65, 66, 67, 68, 77, 81, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 105, [6, 54, 26, 84, 68], ⟨389, true, (110669/1000000)⟩⟩, ⟨.polynomial 16, [19, 4, 27, 80, 68], ⟨489, true, (68719/500000)⟩⟩, ⟨.polynomial 17, [29, 77, 96, 6, 59], ⟨59, true, (11571/100000)⟩⟩, ⟨.polynomial 18, [52, 78, 17, 81, 59], ⟨259, true, (28537/200000)⟩⟩, ⟨.polynomial 111, [82, 46, 15, 79, 50], ⟨149, true, (21153/125000)⟩⟩, ⟨.polynomial 113, [86, 55, 35, 58, 10, 98, 25], ⟨168, true, (29401/250000)⟩⟩, ⟨.polynomial 114, [50, 53, 92, 23, 2, 98, 72], ⟨256, true, (22277/200000)⟩⟩, ⟨.polynomial 106, [96, 33, 39, 54, 3, 57, 74], ⟨279, true, (152833/1000000)⟩⟩]
def state75 : List Endpoint := [⟨279, true, (152833/1000000)⟩, ⟨256, true, (22277/200000)⟩, ⟨168, true, (29401/250000)⟩, ⟨149, true, (21153/125000)⟩, ⟨259, true, (28537/200000)⟩, ⟨59, true, (11571/100000)⟩, ⟨489, true, (68719/500000)⟩, ⟨389, true, (110669/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 24, [59, 97, 85, 32, 104, 23, 70], ⟨17, true, (148863/1000000)⟩⟩, ⟨.polynomial 28, [17, 1, 102, 25, 30, 95, 81], ⟨367, true, (173473/1000000)⟩⟩, ⟨.polynomial 99, [105, 2, 103, 24, 1, 96, 82], ⟨167, true, (21981/200000)⟩⟩, ⟨.polynomial 29, [104, 59, 61, 97, 103, 3, 83], ⟨678, true, (10951/62500)⟩⟩, ⟨.polynomial 115, [31, 42, 91, 20, 30, 25, 79], ⟨346, true, (139221/500000)⟩⟩, ⟨.polynomial 30, [38, 93, 109, 29, 111, 96, 83], ⟨247, true, (33857/200000)⟩⟩, ⟨.polynomial 101, [21, 94, 57, 41, 107, 18, 50], ⟨57, true, (20417/100000)⟩⟩, ⟨.polynomial 34, [105, 47, 10, 104, 29, 43, 75], ⟨157, true, (159271/1000000)⟩⟩]
def state76 : List Endpoint := [⟨157, true, (159271/1000000)⟩, ⟨57, true, (20417/100000)⟩, ⟨247, true, (33857/200000)⟩, ⟨346, true, (139221/500000)⟩, ⟨678, true, (10951/62500)⟩, ⟨167, true, (21981/200000)⟩, ⟨367, true, (173473/1000000)⟩, ⟨17, true, (148863/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 88, [116, 68, 32, 66, 39, 54, 86], ⟨278, true, (67579/250000)⟩⟩, ⟨.polynomial 89, [39, 49, 62, 46, 36, 97, 88], ⟨479, true, (28691/200000)⟩⟩, ⟨.polynomial 37, [18, 47, 35, 98, 24, 50, 89], ⟨789, true, (119913/1000000)⟩⟩, ⟨.polynomial 39, [27, 112, 9], ⟨37, true, (91939/250000)⟩⟩, ⟨.polynomial 40, [0, 90, 100], ⟨79, false, (377659/1000000)⟩⟩, ⟨.polynomial 40, [1, 91, 50], ⟨379, false, (13603/62500)⟩⟩, ⟨.polynomial 41, [118, 13, 99], ⟨14, true, (334863/1000000)⟩⟩, ⟨.polynomial 43, [8, 73, 62], ⟨58, true, (738419/1000000)⟩⟩]
def state77 : List Endpoint := [⟨58, true, (738419/1000000)⟩, ⟨14, true, (334863/1000000)⟩, ⟨379, false, (13603/62500)⟩, ⟨79, false, (377659/1000000)⟩, ⟨37, true, (91939/250000)⟩, ⟨789, true, (119913/1000000)⟩, ⟨479, true, (28691/200000)⟩, ⟨278, true, (67579/250000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨58, true, (738419/1000000)⟩, ⟨14, true, (334863/1000000)⟩, ⟨379, false, (13603/62500)⟩, ⟨79, false, (377659/1000000)⟩, ⟨37, true, (91939/250000)⟩, ⟨789, true, (119913/1000000)⟩, ⟨479, true, (28691/200000)⟩, ⟨278, true, (67579/250000)⟩, ⟨157, true, (159271/1000000)⟩, ⟨57, true, (20417/100000)⟩, ⟨247, true, (33857/200000)⟩, ⟨346, true, (139221/500000)⟩, ⟨678, true, (10951/62500)⟩, ⟨167, true, (21981/200000)⟩, ⟨367, true, (173473/1000000)⟩, ⟨17, true, (148863/1000000)⟩, ⟨279, true, (152833/1000000)⟩, ⟨256, true, (22277/200000)⟩, ⟨168, true, (29401/250000)⟩, ⟨259, true, (28537/200000)⟩, ⟨59, true, (11571/100000)⟩, ⟨489, true, (68719/500000)⟩, ⟨389, true, (110669/1000000)⟩, ⟨358, true, (52151/500000)⟩, ⟨579, false, (124059/500000)⟩, ⟨357, true, (142773/1000000)⟩, ⟨589, true, (11451/100000)⟩, ⟨138, true, (108681/1000000)⟩, ⟨38, true, (26387/250000)⟩, ⟨36, true, (101283/1000000)⟩, ⟨69, true, (47759/250000)⟩, ⟨15, true, (59219/500000)⟩, ⟨456, true, (357959/1000000)⟩, ⟨129, true, (352339/1000000)⟩, ⟨48, true, (452187/1000000)⟩, ⟨37, false, (123101/250000)⟩, ⟨39, true, (184267/250000)⟩, ⟨457, true, (4787/31250)⟩, ⟨79, true, (253011/1000000)⟩, ⟨179, true, (180663/1000000)⟩, ⟨579, true, (981/10000)⟩, ⟨679, true, (68609/500000)⟩, ⟨237, true, (257179/1000000)⟩, ⟨679, false, (212913/1000000)⟩, ⟨356, false, (115577/200000)⟩, ⟨78, false, (121747/250000)⟩, ⟨27, false, (450033/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (23329/31250)⟩, ⟨235, false, (23329/31250)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨89, false, (109437/125000)⟩, ⟨58, false, (109437/125000)⟩, ⟨48, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨23, false, (1609444381/3906250000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨349, true, (74547939641/343750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 32, 33, 34, 36, 38, 42, 44, 51, 52, 53, 55, 56, 57, 58, 59, 61, 64, 65, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 116, [86, 83, 18], ⟨18, true, (75901/250000)⟩⟩, ⟨.polynomial 44, [85, 84, 13], ⟨78, true, (5644/15625)⟩⟩, ⟨.polynomial 46, [44, 18, 73], ⟨239, true, (125753/250000)⟩⟩, ⟨.polynomial 47, [13, 19, 9], ⟨249, true, (465573/1000000)⟩⟩, ⟨.polynomial 90, [83, 82, 17], ⟨127, true, (59181/200000)⟩⟩, ⟨.polynomial 51, [12, 21, 10], ⟨289, true, (271531/500000)⟩⟩, ⟨.polynomial 52, [20, 77, 47], ⟨369, true, (403691/1000000)⟩⟩, ⟨.polynomial 53, [72, 46, 12], ⟨189, true, (49197/125000)⟩⟩]
def state78 : List Endpoint := [⟨189, true, (49197/125000)⟩, ⟨369, true, (403691/1000000)⟩, ⟨289, true, (271531/500000)⟩, ⟨127, true, (59181/200000)⟩, ⟨249, true, (465573/1000000)⟩, ⟨239, true, (125753/250000)⟩, ⟨78, true, (5644/15625)⟩, ⟨18, true, (75901/250000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 54, [20, 49, 13], ⟨689, true, (432347/1000000)⟩⟩, ⟨.polynomial 55, [98, 54], ⟨28, true, (29237/200000)⟩⟩, ⟨.polynomial 107, [53, 34], ⟨569, false, (4392/15625)⟩⟩, ⟨.polynomial 92, [43, 55], ⟨345, true, (623/4000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,9, false⟩, [58, 90, 96, 102, 32, 31, 52], ⟨569, true, (13869/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [76, 90, 43, 103, 22, 93, 53], ⟨567, true, (56269/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,9, true⟩, [49, 28, 98, 43, 50, 52], ⟨69, true, (191251/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [50, 29, 99, 44, 46, 88, 23], ⟨156, true, (2932/15625)⟩⟩]
def state79 : List Endpoint := [⟨156, true, (2932/15625)⟩, ⟨69, true, (191251/1000000)⟩, ⟨567, true, (56269/500000)⟩, ⟨569, true, (13869/125000)⟩, ⟨345, true, (623/4000)⟩, ⟨569, false, (4392/15625)⟩, ⟨28, true, (29237/200000)⟩, ⟨689, true, (432347/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [77, 9, 1, 45, 50, 91, 37], ⟨468, true, (135657/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,2, true⟩, [78, 88, 55, 21, 81, 80], ⟨27, false, (44937/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [79, 89, 56, 22, 46, 75], ⟨78, false, (482331/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [80, 90, 57, 23, 19, 42, 45], ⟨578, true, (89559/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [80, 57, 29, 107, 48, 95, 43], ⟨378, true, (97309/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,5, false⟩, [79, 1, 19, 30, 79], ⟨57, false, (167581/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [80, 2, 20, 31, 84, 45], ⟨357, false, (71473/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [81, 3, 21, 32, 81], ⟨578, false, (31011/100000)⟩⟩]
def state80 : List Endpoint := [⟨578, false, (31011/100000)⟩, ⟨357, false, (71473/250000)⟩, ⟨57, false, (167581/500000)⟩, ⟨378, true, (97309/1000000)⟩, ⟨578, true, (89559/500000)⟩, ⟨78, false, (482331/1000000)⟩, ⟨27, false, (44937/100000)⟩, ⟨468, true, (135657/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [5, 36, 107, 108, 33, 24], ⟨56, true, (11359/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [6, 37, 108, 109, 87, 2, 48], ⟨356, false, (143269/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,9, true⟩, [7, 38, 109, 110, 87, 28, 48], ⟨369, false, (535727/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [8, 39, 110, 111, 85, 3], ⟨568, false, (23907/40000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [9, 40, 111, 112, 113, 67, 20], ⟨169, true, (167857/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 7,9, true⟩, [10, 41, 112, 113, 32, 34], ⟨679, false, (208903/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [87, 21, 15, 113, 58, 66], ⟨36, true, (12669/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [88, 22, 16, 114, 122, 113, 28], ⟨236, true, (136553/1000000)⟩⟩]
def state81 : List Endpoint := [⟨236, true, (136553/1000000)⟩, ⟨36, true, (12669/125000)⟩, ⟨679, false, (208903/1000000)⟩, ⟨169, true, (167857/1000000)⟩, ⟨568, false, (23907/40000)⟩, ⟨369, false, (535727/1000000)⟩, ⟨356, false, (143269/250000)⟩, ⟨56, true, (11359/62500)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [89, 37, 70, 30, 123, 114, 29], ⟨237, true, (65541/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [88, 58, 113, 0, 110, 26, 20], ⟨679, true, (138009/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [86, 102, 29, 44, 53, 103, 100], ⟨579, true, (98291/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [85, 15, 42, 115, 68, 101, 27], ⟨179, true, (182251/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [85, 7, 113, 115, 117, 32], ⟨246, true, (189421/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [86, 8, 114, 116, 119, 64, 59], ⟨368, true, (98447/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [12, 24, 52, 63, 74, 58, 23], ⟨79, true, (256549/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [12, 5, 110, 53, 27, 71, 108], ⟨457, true, (3879/25000)⟩⟩]
def state82 : List Endpoint := [⟨457, true, (3879/25000)⟩, ⟨79, true, (256549/1000000)⟩, ⟨368, true, (98447/1000000)⟩, ⟨246, true, (189421/1000000)⟩, ⟨179, true, (182251/1000000)⟩, ⟨579, true, (98291/1000000)⟩, ⟨679, true, (138009/1000000)⟩, ⟨237, true, (65541/250000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨457, true, (3879/25000)⟩, ⟨79, true, (256549/1000000)⟩, ⟨368, true, (98447/1000000)⟩, ⟨246, true, (189421/1000000)⟩, ⟨179, true, (182251/1000000)⟩, ⟨579, true, (98291/1000000)⟩, ⟨679, true, (138009/1000000)⟩, ⟨237, true, (65541/250000)⟩, ⟨236, true, (136553/1000000)⟩, ⟨36, true, (12669/125000)⟩, ⟨679, false, (208903/1000000)⟩, ⟨169, true, (167857/1000000)⟩, ⟨568, false, (23907/40000)⟩, ⟨369, false, (535727/1000000)⟩, ⟨356, false, (143269/250000)⟩, ⟨56, true, (11359/62500)⟩, ⟨57, false, (167581/500000)⟩, ⟨378, true, (97309/1000000)⟩, ⟨578, true, (89559/500000)⟩, ⟨78, false, (482331/1000000)⟩, ⟨27, false, (44937/100000)⟩, ⟨468, true, (135657/500000)⟩, ⟨156, true, (2932/15625)⟩, ⟨69, true, (191251/1000000)⟩, ⟨567, true, (56269/500000)⟩, ⟨569, true, (13869/125000)⟩, ⟨345, true, (623/4000)⟩, ⟨569, false, (4392/15625)⟩, ⟨28, true, (29237/200000)⟩, ⟨289, true, (271531/500000)⟩, ⟨78, true, (5644/15625)⟩, ⟨18, true, (75901/250000)⟩, ⟨14, true, (334863/1000000)⟩, ⟨37, true, (91939/250000)⟩, ⟨789, true, (119913/1000000)⟩, ⟨479, true, (28691/200000)⟩, ⟨57, true, (20417/100000)⟩, ⟨346, true, (139221/500000)⟩, ⟨678, true, (10951/62500)⟩, ⟨367, true, (173473/1000000)⟩, ⟨17, true, (148863/1000000)⟩, ⟨279, true, (152833/1000000)⟩, ⟨256, true, (22277/200000)⟩, ⟨59, true, (11571/100000)⟩, ⟨489, true, (68719/500000)⟩, ⟨389, true, (110669/1000000)⟩, ⟨358, true, (52151/500000)⟩, ⟨357, true, (142773/1000000)⟩, ⟨38, true, (26387/250000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (23329/31250)⟩, ⟨235, false, (23329/31250)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨89, false, (109437/125000)⟩, ⟨58, false, (109437/125000)⟩, ⟨48, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨23, false, (1609444381/3906250000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨349, true, (74547939641/343750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 34, 38, 39, 41, 44, 45, 46, 49, 51, 52, 54, 55, 56, 57, 60, 61, 62, 63, 65, 68, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 3,5, true⟩, [12, 38, 18, 24, 14, 46], ⟨357, false, (138763/500000)⟩⟩, ⟨.polynomial 60, [87, 7], ⟨39, true, (737859/1000000)⟩⟩, ⟨.polynomial 62, [88, 8], ⟨89, true, (737859/1000000)⟩⟩, ⟨.polynomial 63, [95, 93, 6], ⟨24, true, (375421/1000000)⟩⟩, ⟨.polynomial 64, [96, 19, 46], ⟨25, true, (386129/1000000)⟩⟩, ⟨.polynomial 0, [97, 28, 84], ⟨29, true, (377251/1000000)⟩⟩, ⟨.polynomial 1, [15, 96, 43], ⟨34, true, (236397/500000)⟩⟩, ⟨.polynomial 117, [40, 43, 54], ⟨35, true, (714699/1000000)⟩⟩]
def state83 : List Endpoint := [⟨35, true, (714699/1000000)⟩, ⟨34, true, (236397/500000)⟩, ⟨29, true, (377251/1000000)⟩, ⟨25, true, (386129/1000000)⟩, ⟨24, true, (375421/1000000)⟩, ⟨89, true, (737859/1000000)⟩, ⟨39, true, (737859/1000000)⟩, ⟨357, false, (138763/500000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 65, [17, 94, 47], ⟨37, true, (14713/40000)⟩⟩, ⟨.polynomial 66, [72, 10, 82], ⟨37, false, (244433/500000)⟩⟩, ⟨.polynomial 66, [73, 1, 83], ⟨79, false, (37759/100000)⟩⟩, ⟨.polynomial 67, [100, 47, 11], ⟨45, true, (45233/100000)⟩⟩, ⟨.polynomial 69, [102, 97, 33], ⟨48, true, (228657/500000)⟩⟩, ⟨.polynomial 108, [49, 43, 31], ⟨58, true, (93063/125000)⟩⟩, ⟨.polynomial 72, [22, 95, 88], ⟨123, true, (322553/1000000)⟩⟩, ⟨.polynomial 73, [22, 56, 88], ⟨239, true, (507997/1000000)⟩⟩]
def state84 : List Endpoint := [⟨239, true, (507997/1000000)⟩, ⟨123, true, (322553/1000000)⟩, ⟨58, true, (93063/125000)⟩, ⟨48, true, (228657/500000)⟩, ⟨45, true, (45233/100000)⟩, ⟨79, false, (37759/100000)⟩, ⟨37, false, (244433/500000)⟩, ⟨37, true, (14713/40000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 74, [58, 97, 38], ⟨125, true, (392033/1000000)⟩⟩, ⟨.polynomial 76, [98, 96, 28], ⟨129, true, (353857/1000000)⟩⟩, ⟨.polynomial 112, [65, 57, 42], ⟨356, true, (26799/62500)⟩⟩, ⟨.polynomial 77, [19, 88, 43], ⟨456, true, (180349/500000)⟩⟩, ⟨.polynomial 109, [89, 55, 26], ⟨469, true, (5851/15625)⟩⟩, ⟨.polynomial 78, [30, 22, 19, 107, 11], ⟨69, true, (38711/200000)⟩⟩, ⟨.polynomial 79, [70, 0, 20, 107, 81], ⟨36, true, (50857/500000)⟩⟩, ⟨.polynomial 118, [9, 110, 66, 54, 82], ⟨15, true, (119211/1000000)⟩⟩]
def state85 : List Endpoint := [⟨15, true, (119211/1000000)⟩, ⟨36, true, (50857/500000)⟩, ⟨69, true, (38711/200000)⟩, ⟨469, true, (5851/15625)⟩, ⟨456, true, (180349/500000)⟩, ⟨356, true, (26799/62500)⟩, ⟨129, true, (353857/1000000)⟩, ⟨125, true, (392033/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 110, [60, 109, 10, 110, 43], ⟨56, true, (182917/1000000)⟩⟩, ⟨.polynomial 80, [118, 70, 23, 109, 81], ⟨38, true, (52853/500000)⟩⟩, ⟨.polynomial 9, [11, 103, 110, 104, 84], ⟨138, true, (13601/125000)⟩⟩, ⟨.polynomial 119, [22, 32, 70, 109, 43], ⟨259, true, (2271/15625)⟩⟩, ⟨.polynomial 11, [20, 99, 71, 54, 90], ⟨359, true, (122447/1000000)⟩⟩, ⟨.polynomial 12, [15, 100, 72, 101, 91], ⟨589, true, (115941/1000000)⟩⟩, ⟨.polynomial 104, [21, 35, 66, 103, 19], ⟨357, true, (29207/200000)⟩⟩, ⟨.polynomial 104, [20, 30, 67, 104, 22], ⟨579, false, (29159/125000)⟩⟩]
def state86 : List Endpoint := [⟨579, false, (29159/125000)⟩, ⟨357, true, (29207/200000)⟩, ⟨589, true, (115941/1000000)⟩, ⟨359, true, (122447/1000000)⟩, ⟨259, true, (2271/15625)⟩, ⟨138, true, (13601/125000)⟩, ⟨38, true, (52853/500000)⟩, ⟨56, true, (182917/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 15, [6, 104, 18, 109, 93], ⟨358, true, (105609/1000000)⟩⟩, ⟨.polynomial 105, [7, 77, 30, 110, 94], ⟨389, true, (55529/500000)⟩⟩, ⟨.polynomial 16, [21, 4, 31, 106, 94], ⟨489, true, (138941/1000000)⟩⟩, ⟨.polynomial 17, [33, 103, 122, 6, 85], ⟨59, true, (57977/500000)⟩⟩, ⟨.polynomial 111, [107, 47, 15, 104, 63], ⟨149, true, (17943/100000)⟩⟩, ⟨.polynomial 113, [111, 67, 39, 77, 10, 123, 27], ⟨168, true, (119393/1000000)⟩⟩, ⟨.polynomial 114, [63, 66, 117, 24, 10, 123, 97], ⟨256, true, (2261/20000)⟩⟩, ⟨.polynomial 106, [121, 36, 44, 67, 11, 69, 99], ⟨279, true, (77379/500000)⟩⟩]
def state87 : List Endpoint := [⟨279, true, (77379/500000)⟩, ⟨256, true, (2261/20000)⟩, ⟨168, true, (119393/1000000)⟩, ⟨149, true, (17943/100000)⟩, ⟨59, true, (57977/500000)⟩, ⟨489, true, (138941/1000000)⟩, ⟨389, true, (55529/500000)⟩, ⟨358, true, (105609/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨279, true, (77379/500000)⟩, ⟨256, true, (2261/20000)⟩, ⟨168, true, (119393/1000000)⟩, ⟨149, true, (17943/100000)⟩, ⟨59, true, (57977/500000)⟩, ⟨489, true, (138941/1000000)⟩, ⟨389, true, (55529/500000)⟩, ⟨358, true, (105609/1000000)⟩, ⟨579, false, (29159/125000)⟩, ⟨357, true, (29207/200000)⟩, ⟨589, true, (115941/1000000)⟩, ⟨359, true, (122447/1000000)⟩, ⟨259, true, (2271/15625)⟩, ⟨138, true, (13601/125000)⟩, ⟨38, true, (52853/500000)⟩, ⟨56, true, (182917/1000000)⟩, ⟨15, true, (119211/1000000)⟩, ⟨36, true, (50857/500000)⟩, ⟨69, true, (38711/200000)⟩, ⟨456, true, (180349/500000)⟩, ⟨356, true, (26799/62500)⟩, ⟨129, true, (353857/1000000)⟩, ⟨125, true, (392033/1000000)⟩, ⟨239, true, (507997/1000000)⟩, ⟨58, true, (93063/125000)⟩, ⟨48, true, (228657/500000)⟩, ⟨45, true, (45233/100000)⟩, ⟨37, false, (244433/500000)⟩, ⟨37, true, (14713/40000)⟩, ⟨34, true, (236397/500000)⟩, ⟨29, true, (377251/1000000)⟩, ⟨25, true, (386129/1000000)⟩, ⟨24, true, (375421/1000000)⟩, ⟨39, true, (737859/1000000)⟩, ⟨357, false, (138763/500000)⟩, ⟨457, true, (3879/25000)⟩, ⟨79, true, (256549/1000000)⟩, ⟨368, true, (98447/1000000)⟩, ⟨179, true, (182251/1000000)⟩, ⟨579, true, (98291/1000000)⟩, ⟨679, true, (138009/1000000)⟩, ⟨237, true, (65541/250000)⟩, ⟨679, false, (208903/1000000)⟩, ⟨369, false, (535727/1000000)⟩, ⟨356, false, (143269/250000)⟩, ⟨378, true, (97309/1000000)⟩, ⟨578, true, (89559/500000)⟩, ⟨78, false, (482331/1000000)⟩, ⟨27, false, (44937/100000)⟩, ⟨567, true, (56269/500000)⟩, ⟨345, true, (623/4000)⟩, ⟨289, true, (271531/500000)⟩, ⟨78, true, (5644/15625)⟩, ⟨14, true, (334863/1000000)⟩, ⟨789, true, (119913/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (23329/31250)⟩, ⟨235, false, (23329/31250)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨89, false, (109437/125000)⟩, ⟨58, false, (109437/125000)⟩, ⟨48, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨23, false, (1609444381/3906250000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨349, true, (74547939641/343750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 26, 27, 28, 30, 31, 33, 34, 35, 36, 38, 39, 40, 41, 42, 44, 45, 46, 47, 50, 53, 54, 57, 58, 59, 60, 64, 66, 69, 70, 72, 74, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.polynomial 24, [53, 87, 75, 31, 94, 22, 60], ⟨17, true, (2344/15625)⟩⟩, ⟨.polynomial 28, [18, 1, 92, 24, 29, 85, 71], ⟨367, true, (175617/1000000)⟩⟩, ⟨.polynomial 99, [95, 2, 93, 23, 1, 86, 72], ⟨167, true, (110677/1000000)⟩⟩, ⟨.polynomial 29, [94, 54, 55, 87, 93, 3, 73], ⟨678, true, (88981/500000)⟩⟩, ⟨.polynomial 115, [30, 41, 81, 21, 29, 24, 69], ⟨346, true, (142821/500000)⟩⟩, ⟨.polynomial 30, [37, 83, 99, 28, 101, 86, 73], ⟨247, true, (85079/500000)⟩⟩, ⟨.polynomial 101, [21, 84, 55, 39, 97, 17, 49], ⟨57, true, (26001/125000)⟩⟩, ⟨.polynomial 34, [95, 46, 10, 94, 28, 42, 65], ⟨157, true, (80799/500000)⟩⟩]
def state88 : List Endpoint := [⟨157, true, (80799/500000)⟩, ⟨57, true, (26001/125000)⟩, ⟨247, true, (85079/500000)⟩, ⟨346, true, (142821/500000)⟩, ⟨678, true, (88981/500000)⟩, ⟨167, true, (110677/1000000)⟩, ⟨367, true, (175617/1000000)⟩, ⟨17, true, (2344/15625)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 88, [106, 62, 31, 60, 38, 53, 76], ⟨278, true, (275947/1000000)⟩⟩, ⟨.polynomial 89, [38, 48, 59, 45, 35, 87, 78], ⟨479, true, (146719/1000000)⟩⟩, ⟨.polynomial 37, [17, 46, 34, 88, 24, 49, 79], ⟨789, true, (60929/500000)⟩⟩, ⟨.polynomial 39, [28, 102, 9], ⟨37, true, (370331/1000000)⟩⟩, ⟨.polynomial 40, [0, 80, 90], ⟨79, false, (93771/250000)⟩⟩, ⟨.polynomial 40, [1, 81, 49], ⟨379, false, (42307/200000)⟩⟩, ⟨.polynomial 41, [108, 13, 89], ⟨14, true, (21001/62500)⟩⟩, ⟨.polynomial 43, [8, 67, 61], ⟨58, true, (374171/500000)⟩⟩]
def state89 : List Endpoint := [⟨58, true, (374171/500000)⟩, ⟨14, true, (21001/62500)⟩, ⟨379, false, (42307/200000)⟩, ⟨79, false, (93771/250000)⟩, ⟨37, true, (370331/1000000)⟩, ⟨789, true, (60929/500000)⟩, ⟨479, true, (146719/1000000)⟩, ⟨278, true, (275947/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 116, [109, 106, 18], ⟨18, true, (305393/1000000)⟩⟩, ⟨.polynomial 44, [108, 107, 13], ⟨78, true, (181981/500000)⟩⟩, ⟨.polynomial 120, [0, 54, 7], ⟨89, true, (742369/1000000)⟩⟩, ⟨.polynomial 46, [60, 19, 97], ⟨239, true, (254961/500000)⟩⟩, ⟨.polynomial 47, [14, 20, 10], ⟨249, true, (94327/200000)⟩⟩, ⟨.polynomial 90, [107, 106, 18], ⟨127, true, (296677/1000000)⟩⟩, ⟨.polynomial 51, [13, 22, 11], ⟨289, true, (552563/1000000)⟩⟩, ⟨.polynomial 52, [21, 101, 63], ⟨369, true, (203313/500000)⟩⟩]
def state90 : List Endpoint := [⟨369, true, (203313/500000)⟩, ⟨289, true, (552563/1000000)⟩, ⟨127, true, (296677/1000000)⟩, ⟨249, true, (94327/200000)⟩, ⟨239, true, (254961/500000)⟩, ⟨89, true, (742369/1000000)⟩, ⟨78, true, (181981/500000)⟩, ⟨18, true, (305393/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 53, [96, 62, 13], ⟨189, true, (397109/1000000)⟩⟩, ⟨.polynomial 54, [21, 65, 14], ⟨689, true, (437829/1000000)⟩⟩, ⟨.polynomial 55, [122, 73], ⟨28, true, (29491/200000)⟩⟩, ⟨.polynomial 107, [69, 35], ⟨569, false, (27061/100000)⟩⟩, ⟨.polynomial 92, [47, 72], ⟨345, true, (79319/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,9, false⟩, [77, 114, 120, 126, 33, 41, 68], ⟨569, true, (27921/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [100, 114, 48, 127, 23, 117, 69], ⟨567, true, (22643/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,9, true⟩, [58, 29, 122, 48, 64, 67], ⟨69, true, (38749/200000)⟩⟩]
def state91 : List Endpoint := [⟨69, true, (38749/200000)⟩, ⟨567, true, (22643/200000)⟩, ⟨569, true, (27921/250000)⟩, ⟨345, true, (79319/500000)⟩, ⟨569, false, (27061/100000)⟩, ⟨28, true, (29491/200000)⟩, ⟨689, true, (437829/1000000)⟩, ⟨189, true, (397109/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨69, true, (38749/200000)⟩, ⟨567, true, (22643/200000)⟩, ⟨569, true, (27921/250000)⟩, ⟨345, true, (79319/500000)⟩, ⟨569, false, (27061/100000)⟩, ⟨28, true, (29491/200000)⟩, ⟨689, true, (437829/1000000)⟩, ⟨189, true, (397109/1000000)⟩, ⟨369, true, (203313/500000)⟩, ⟨289, true, (552563/1000000)⟩, ⟨127, true, (296677/1000000)⟩, ⟨249, true, (94327/200000)⟩, ⟨239, true, (254961/500000)⟩, ⟨89, true, (742369/1000000)⟩, ⟨78, true, (181981/500000)⟩, ⟨18, true, (305393/1000000)⟩, ⟨58, true, (374171/500000)⟩, ⟨14, true, (21001/62500)⟩, ⟨379, false, (42307/200000)⟩, ⟨79, false, (93771/250000)⟩, ⟨37, true, (370331/1000000)⟩, ⟨789, true, (60929/500000)⟩, ⟨479, true, (146719/1000000)⟩, ⟨278, true, (275947/1000000)⟩, ⟨157, true, (80799/500000)⟩, ⟨57, true, (26001/125000)⟩, ⟨247, true, (85079/500000)⟩, ⟨346, true, (142821/500000)⟩, ⟨678, true, (88981/500000)⟩, ⟨367, true, (175617/1000000)⟩, ⟨279, true, (77379/500000)⟩, ⟨256, true, (2261/20000)⟩, ⟨59, true, (57977/500000)⟩, ⟨489, true, (138941/1000000)⟩, ⟨389, true, (55529/500000)⟩, ⟨358, true, (105609/1000000)⟩, ⟨357, true, (29207/200000)⟩, ⟨589, true, (115941/1000000)⟩, ⟨259, true, (2271/15625)⟩, ⟨138, true, (13601/125000)⟩, ⟨38, true, (52853/500000)⟩, ⟨15, true, (119211/1000000)⟩, ⟨36, true, (50857/500000)⟩, ⟨456, true, (180349/500000)⟩, ⟨129, true, (353857/1000000)⟩, ⟨48, true, (228657/500000)⟩, ⟨37, false, (244433/500000)⟩, ⟨39, true, (737859/1000000)⟩, ⟨357, false, (138763/500000)⟩, ⟨457, true, (3879/25000)⟩, ⟨79, true, (256549/1000000)⟩, ⟨179, true, (182251/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨258, false, (52103996123/62500000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (23329/31250)⟩, ⟨235, false, (23329/31250)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨89, false, (109437/125000)⟩, ⟨58, false, (109437/125000)⟩, ⟨48, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨23, false, (1609444381/3906250000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨349, true, (74547939641/343750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 33, 36, 37, 38, 39, 41, 42, 44, 45, 46, 48, 49, 51, 53, 57, 59, 65, 66, 67, 68, 70, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [46, 29, 88, 42, 41, 77, 24], ⟨156, true, (94567/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [66, 9, 1, 43, 46, 80, 34], ⟨468, true, (275263/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,2, true⟩, [67, 77, 52, 22, 70, 69], ⟨27, false, (448773/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [68, 78, 53, 23, 43, 64], ⟨78, false, (239071/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [69, 79, 54, 24, 20, 39, 41], ⟨578, true, (90733/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [69, 54, 30, 96, 45, 84, 40], ⟨378, true, (24389/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,5, false⟩, [68, 1, 20, 31, 68], ⟨57, false, (82517/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [69, 2, 21, 32, 69], ⟨578, false, (151763/500000)⟩⟩]
def state92 : List Endpoint := [⟨578, false, (151763/500000)⟩, ⟨57, false, (82517/250000)⟩, ⟨378, true, (24389/250000)⟩, ⟨578, true, (90733/500000)⟩, ⟨78, false, (239071/500000)⟩, ⟨27, false, (448773/1000000)⟩, ⟨468, true, (275263/1000000)⟩, ⟨156, true, (94567/500000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [4, 36, 95, 96, 33, 24], ⟨56, true, (46503/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, true⟩, [5, 37, 96, 97, 59, 22], ⟨69, true, (48573/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [6, 38, 97, 98, 76, 58, 45], ⟨356, false, (568543/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,9, true⟩, [7, 39, 98, 99, 76, 29, 45], ⟨369, false, (53181/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [8, 40, 99, 100, 74, 4], ⟨568, false, (14849/25000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [9, 41, 100, 101, 102, 64, 20], ⟨169, true, (169509/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 7,9, true⟩, [10, 42, 101, 102, 33, 35], ⟨679, false, (205473/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [76, 21, 5, 102, 55, 62], ⟨36, true, (101837/1000000)⟩⟩]
def state93 : List Endpoint := [⟨36, true, (101837/1000000)⟩, ⟨679, false, (205473/1000000)⟩, ⟨169, true, (169509/1000000)⟩, ⟨568, false, (14849/25000)⟩, ⟨369, false, (53181/100000)⟩, ⟨356, false, (568543/1000000)⟩, ⟨69, true, (48573/250000)⟩, ⟨56, true, (46503/250000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [77, 22, 6, 103, 111, 102, 28], ⟨236, true, (137287/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [78, 38, 67, 31, 112, 103, 29], ⟨237, true, (266323/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [77, 54, 102, 0, 99, 26, 20], ⟨679, true, (27747/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [75, 91, 29, 45, 57, 92, 89], ⟨579, true, (49287/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [74, 15, 43, 104, 64, 90, 27], ⟨179, true, (91853/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [74, 7, 102, 104, 106, 32], ⟨246, true, (190411/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [75, 8, 103, 105, 108, 61, 56], ⟨368, true, (24633/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [12, 24, 52, 59, 70, 55, 13], ⟨79, true, (64979/250000)⟩⟩]
def state94 : List Endpoint := [⟨79, true, (64979/250000)⟩, ⟨368, true, (24633/250000)⟩, ⟨246, true, (190411/1000000)⟩, ⟨179, true, (91853/500000)⟩, ⟨579, true, (49287/500000)⟩, ⟨679, true, (27747/200000)⟩, ⟨237, true, (266323/1000000)⟩, ⟨236, true, (137287/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [12, 5, 99, 53, 27, 67, 97], ⟨457, true, (19617/125000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 3,5, true⟩, [12, 53, 20, 26, 14, 60], ⟨357, false, (4214/15625)⟩⟩, ⟨.polynomial 60, [114, 7], ⟨39, true, (147717/200000)⟩⟩, ⟨.polynomial 63, [121, 119, 5], ⟨24, true, (376411/1000000)⟩⟩, ⟨.polynomial 64, [122, 19, 59], ⟨25, true, (196031/500000)⟩⟩, ⟨.polynomial 0, [123, 19, 110], ⟨29, true, (95073/250000)⟩⟩, ⟨.polynomial 1, [14, 122, 57], ⟨34, true, (480479/1000000)⟩⟩, ⟨.polynomial 117, [51, 56, 67], ⟨35, true, (362187/500000)⟩⟩]
def state95 : List Endpoint := [⟨35, true, (362187/500000)⟩, ⟨34, true, (480479/1000000)⟩, ⟨29, true, (95073/250000)⟩, ⟨25, true, (196031/500000)⟩, ⟨24, true, (376411/1000000)⟩, ⟨39, true, (147717/200000)⟩, ⟨357, false, (4214/15625)⟩, ⟨457, true, (19617/125000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨35, true, (362187/500000)⟩, ⟨34, true, (480479/1000000)⟩, ⟨29, true, (95073/250000)⟩, ⟨25, true, (196031/500000)⟩, ⟨24, true, (376411/1000000)⟩, ⟨39, true, (147717/200000)⟩, ⟨357, false, (4214/15625)⟩, ⟨457, true, (19617/125000)⟩, ⟨79, true, (64979/250000)⟩, ⟨368, true, (24633/250000)⟩, ⟨179, true, (91853/500000)⟩, ⟨579, true, (49287/500000)⟩, ⟨679, true, (27747/200000)⟩, ⟨237, true, (266323/1000000)⟩, ⟨236, true, (137287/1000000)⟩, ⟨36, true, (101837/1000000)⟩, ⟨679, false, (205473/1000000)⟩, ⟨169, true, (169509/1000000)⟩, ⟨369, false, (53181/100000)⟩, ⟨356, false, (568543/1000000)⟩, ⟨57, false, (82517/250000)⟩, ⟨378, true, (24389/250000)⟩, ⟨578, true, (90733/500000)⟩, ⟨78, false, (239071/500000)⟩, ⟨27, false, (448773/1000000)⟩, ⟨468, true, (275263/1000000)⟩, ⟨156, true, (94567/500000)⟩, ⟨567, true, (22643/200000)⟩, ⟨569, true, (27921/250000)⟩, ⟨345, true, (79319/500000)⟩, ⟨569, false, (27061/100000)⟩, ⟨28, true, (29491/200000)⟩, ⟨289, true, (552563/1000000)⟩, ⟨78, true, (181981/500000)⟩, ⟨18, true, (305393/1000000)⟩, ⟨14, true, (21001/62500)⟩, ⟨789, true, (60929/500000)⟩, ⟨479, true, (146719/1000000)⟩, ⟨57, true, (26001/125000)⟩, ⟨367, true, (175617/1000000)⟩, ⟨279, true, (77379/500000)⟩, ⟨256, true, (2261/20000)⟩, ⟨59, true, (57977/500000)⟩, ⟨489, true, (138941/1000000)⟩, ⟨389, true, (55529/500000)⟩, ⟨357, true, (29207/200000)⟩, ⟨38, true, (52853/500000)⟩, ⟨189, false, (69/100)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (23329/31250)⟩, ⟨235, false, (23329/31250)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨89, false, (109437/125000)⟩, ⟨58, false, (109437/125000)⟩, ⟨48, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (74547939641/343750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 41, 46, 47, 49, 53, 54, 57, 61, 62, 63, 64, 65, 66, 68, 72, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.polynomial 65, [15, 80, 39], ⟨37, true, (185227/500000)⟩⟩, ⟨.polynomial 66, [60, 9, 69], ⟨37, false, (485499/1000000)⟩⟩, ⟨.polynomial 66, [61, 1, 70], ⟨79, false, (374961/1000000)⟩⟩, ⟨.polynomial 67, [86, 41, 10], ⟨45, true, (57243/125000)⟩⟩, ⟨.polynomial 69, [88, 83, 29], ⟨48, true, (461263/1000000)⟩⟩, ⟨.polynomial 108, [43, 38, 27], ⟨58, true, (188359/250000)⟩⟩, ⟨.polynomial 121, [39, 14, 42], ⟨89, true, (93217/125000)⟩⟩, ⟨.polynomial 72, [21, 82, 76], ⟨123, true, (323287/1000000)⟩⟩]
def state96 : List Endpoint := [⟨123, true, (323287/1000000)⟩, ⟨89, true, (93217/125000)⟩, ⟨58, true, (188359/250000)⟩, ⟨48, true, (461263/1000000)⟩, ⟨45, true, (57243/125000)⟩, ⟨79, false, (374961/1000000)⟩, ⟨37, false, (485499/1000000)⟩, ⟨37, true, (185227/500000)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 73, [21, 48, 76], ⟨239, true, (514081/1000000)⟩⟩, ⟨.polynomial 74, [50, 84, 35], ⟨125, true, (24699/62500)⟩⟩, ⟨.polynomial 76, [85, 83, 27], ⟨129, true, (355509/1000000)⟩⟩, ⟨.polynomial 112, [56, 50, 38], ⟨356, true, (434867/1000000)⟩⟩, ⟨.polynomial 77, [19, 76, 39], ⟨456, true, (363151/1000000)⟩⟩, ⟨.polynomial 109, [77, 50, 25], ⟨469, true, (189227/500000)⟩⟩, ⟨.polynomial 78, [29, 22, 19, 94, 12], ⟨69, true, (195999/1000000)⟩⟩, ⟨.polynomial 79, [61, 0, 20, 94, 70], ⟨36, true, (102121/1000000)⟩⟩]
def state97 : List Endpoint := [⟨36, true, (102121/1000000)⟩, ⟨69, true, (195999/1000000)⟩, ⟨469, true, (189227/500000)⟩, ⟨456, true, (363151/1000000)⟩, ⟨356, true, (434867/1000000)⟩, ⟨129, true, (355509/1000000)⟩, ⟨125, true, (24699/62500)⟩, ⟨239, true, (514081/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 118, [10, 97, 58, 50, 71], ⟨15, true, (120481/1000000)⟩⟩, ⟨.polynomial 110, [55, 96, 11, 97, 40], ⟨56, true, (187003/1000000)⟩⟩, ⟨.polynomial 80, [105, 62, 23, 96, 70], ⟨38, true, (21169/200000)⟩⟩, ⟨.polynomial 9, [11, 90, 97, 91, 73], ⟨138, true, (6807/62500)⟩⟩, ⟨.polynomial 119, [23, 31, 62, 96, 40], ⟨259, true, (149759/1000000)⟩⟩, ⟨.polynomial 11, [21, 87, 63, 50, 79], ⟨359, true, (31073/250000)⟩⟩, ⟨.polynomial 12, [16, 88, 64, 89, 80], ⟨589, true, (58589/500000)⟩⟩, ⟨.polynomial 104, [22, 34, 61, 91, 20], ⟨357, true, (7449/50000)⟩⟩]
def state98 : List Endpoint := [⟨357, true, (7449/50000)⟩, ⟨589, true, (58589/500000)⟩, ⟨359, true, (31073/250000)⟩, ⟨259, true, (149759/1000000)⟩, ⟨138, true, (6807/62500)⟩, ⟨38, true, (21169/200000)⟩, ⟨56, true, (187003/1000000)⟩, ⟨15, true, (120481/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 104, [21, 30, 62, 92, 23], ⟨579, false, (220759/1000000)⟩⟩, ⟨.polynomial 122, [58, 93, 33, 46, 23], ⟨789, true, (60973/500000)⟩⟩, ⟨.polynomial 15, [7, 93, 20, 97, 83], ⟨358, true, (6671/62500)⟩⟩, ⟨.polynomial 105, [8, 70, 20, 98, 84], ⟨389, true, (56137/500000)⟩⟩, ⟨.polynomial 16, [23, 5, 21, 95, 84], ⟨489, true, (17619/125000)⟩⟩, ⟨.polynomial 123, [110, 6, 22, 92, 76], ⟨59, true, (23261/200000)⟩⟩, ⟨.polynomial 111, [96, 47, 16, 93, 60], ⟨149, true, (188317/1000000)⟩⟩, ⟨.polynomial 114, [59, 62, 104, 25, 10, 110, 86], ⟨256, true, (1793/15625)⟩⟩]
def state99 : List Endpoint := [⟨256, true, (1793/15625)⟩, ⟨149, true, (188317/1000000)⟩, ⟨59, true, (23261/200000)⟩, ⟨489, true, (17619/125000)⟩, ⟨389, true, (56137/500000)⟩, ⟨358, true, (6671/62500)⟩, ⟨789, true, (60973/500000)⟩, ⟨579, false, (220759/1000000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 106, [108, 25, 43, 63, 11, 65, 88], ⟨279, true, (39519/250000)⟩⟩, ⟨.polynomial 24, [68, 109, 98, 36, 116, 23, 84], ⟨17, true, (37849/250000)⟩⟩, ⟨.polynomial 28, [18, 1, 114, 25, 33, 107, 95], ⟨367, true, (177807/1000000)⟩⟩, ⟨.polynomial 99, [117, 2, 115, 24, 1, 108, 96], ⟨167, true, (1746/15625)⟩⟩, ⟨.polynomial 29, [116, 68, 69, 109, 115, 3, 97], ⟨678, true, (180577/1000000)⟩⟩, ⟨.polynomial 115, [33, 46, 104, 21, 32, 25, 93], ⟨346, true, (583/2000)⟩⟩, ⟨.polynomial 30, [42, 106, 121, 29, 123, 108, 97], ⟨247, true, (170943/1000000)⟩⟩, ⟨.polynomial 101, [21, 107, 66, 44, 119, 17, 57], ⟨57, true, (26459/125000)⟩⟩]
def state100 : List Endpoint := [⟨57, true, (26459/125000)⟩, ⟨247, true, (170943/1000000)⟩, ⟨346, true, (583/2000)⟩, ⟨678, true, (180577/1000000)⟩, ⟨167, true, (1746/15625)⟩, ⟨367, true, (177807/1000000)⟩, ⟨17, true, (37849/250000)⟩, ⟨279, true, (39519/250000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def kept101 : List Endpoint := [⟨57, true, (26459/125000)⟩, ⟨247, true, (170943/1000000)⟩, ⟨346, true, (583/2000)⟩, ⟨678, true, (180577/1000000)⟩, ⟨167, true, (1746/15625)⟩, ⟨367, true, (177807/1000000)⟩, ⟨17, true, (37849/250000)⟩, ⟨279, true, (39519/250000)⟩, ⟨256, true, (1793/15625)⟩, ⟨149, true, (188317/1000000)⟩, ⟨59, true, (23261/200000)⟩, ⟨489, true, (17619/125000)⟩, ⟨389, true, (56137/500000)⟩, ⟨358, true, (6671/62500)⟩, ⟨789, true, (60973/500000)⟩, ⟨579, false, (220759/1000000)⟩, ⟨357, true, (7449/50000)⟩, ⟨589, true, (58589/500000)⟩, ⟨359, true, (31073/250000)⟩, ⟨259, true, (149759/1000000)⟩, ⟨138, true, (6807/62500)⟩, ⟨38, true, (21169/200000)⟩, ⟨15, true, (120481/1000000)⟩, ⟨36, true, (102121/1000000)⟩, ⟨69, true, (195999/1000000)⟩, ⟨456, true, (363151/1000000)⟩, ⟨129, true, (355509/1000000)⟩, ⟨239, true, (514081/1000000)⟩, ⟨58, true, (188359/250000)⟩, ⟨48, true, (461263/1000000)⟩, ⟨45, true, (57243/125000)⟩, ⟨37, false, (485499/1000000)⟩, ⟨34, true, (480479/1000000)⟩, ⟨29, true, (95073/250000)⟩, ⟨39, true, (147717/200000)⟩, ⟨357, false, (4214/15625)⟩, ⟨457, true, (19617/125000)⟩, ⟨79, true, (64979/250000)⟩, ⟨179, true, (91853/500000)⟩, ⟨579, true, (49287/500000)⟩, ⟨679, true, (27747/200000)⟩, ⟨237, true, (266323/1000000)⟩, ⟨679, false, (205473/1000000)⟩, ⟨356, false, (568543/1000000)⟩, ⟨378, true, (24389/250000)⟩, ⟨578, true, (90733/500000)⟩, ⟨78, false, (239071/500000)⟩, ⟨27, false, (448773/1000000)⟩, ⟨345, true, (79319/500000)⟩, ⟨78, true, (181981/500000)⟩, ⟨189, false, (69/100)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (23329/31250)⟩, ⟨235, false, (23329/31250)⟩, ⟨89, false, (109437/125000)⟩, ⟨58, false, (109437/125000)⟩, ⟨48, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked101 : references state100 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 29, 31, 34, 35, 36, 38, 41, 42, 45, 46, 47, 48, 50, 51, 52, 53, 56, 59, 61, 62, 63, 64, 69, 73, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept101 := by decide +kernel

def steps101 : List Step := [⟨.polynomial 34, [76, 39, 9, 75, 26, 36, 52], ⟨157, true, (163807/1000000)⟩⟩, ⟨.polynomial 88, [87, 15, 28, 50, 34, 45, 62], ⟨278, true, (140471/500000)⟩⟩, ⟨.polynomial 89, [34, 41, 50, 39, 32, 72, 64], ⟨479, true, (149789/1000000)⟩⟩, ⟨.polynomial 37, [16, 40, 31, 73, 24, 42, 65], ⟨789, true, (123597/1000000)⟩⟩, ⟨.polynomial 38, [89, 28, 76], ⟨29, true, (381999/1000000)⟩⟩, ⟨.polynomial 39, [28, 84, 10], ⟨37, true, (5827/15625)⟩⟩, ⟨.polynomial 41, [88, 12, 73], ⟨14, true, (84349/250000)⟩⟩, ⟨.polynomial 43, [7, 56, 52], ⟨58, true, (7571/10000)⟩⟩]
def state101 : List Endpoint := [⟨58, true, (7571/10000)⟩, ⟨14, true, (84349/250000)⟩, ⟨37, true, (5827/15625)⟩, ⟨29, true, (381999/1000000)⟩, ⟨789, true, (123597/1000000)⟩, ⟨479, true, (149789/1000000)⟩, ⟨278, true, (140471/500000)⟩, ⟨157, true, (163807/1000000)⟩] ++ kept101
theorem checked101 : replayWithCorners facts clauses kept101 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 44, [87, 86, 11], ⟨78, true, (366577/1000000)⟩⟩, ⟨.polynomial 120, [0, 46, 5], ⟨89, true, (75009/100000)⟩⟩, ⟨.polynomial 46, [51, 17, 80], ⟨239, true, (517399/1000000)⟩⟩, ⟨.polynomial 47, [12, 18, 8], ⟨249, true, (59851/125000)⟩⟩, ⟨.polynomial 90, [86, 85, 16], ⟨127, true, (18609/62500)⟩⟩, ⟨.polynomial 51, [11, 20, 9], ⟨289, true, (112523/200000)⟩⟩, ⟨.polynomial 52, [19, 84, 54], ⟨369, true, (204771/500000)⟩⟩, ⟨.polynomial 124, [14, 60, 79], ⟨158, true, (438273/1000000)⟩⟩]
def state102 : List Endpoint := [⟨158, true, (438273/1000000)⟩, ⟨369, true, (204771/500000)⟩, ⟨289, true, (112523/200000)⟩, ⟨127, true, (18609/62500)⟩, ⟨249, true, (59851/125000)⟩, ⟨239, true, (517399/1000000)⟩, ⟨89, true, (75009/100000)⟩, ⟨78, true, (366577/1000000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 53, [80, 54, 12], ⟨189, true, (400303/1000000)⟩⟩, ⟨.polynomial 54, [20, 57, 13], ⟨689, true, (442909/1000000)⟩⟩, ⟨.polynomial 55, [102, 64], ⟨28, true, (148597/1000000)⟩⟩, ⟨.polynomial 107, [61, 34], ⟨569, false, (52403/200000)⟩⟩, ⟨.polynomial 92, [45, 63], ⟨345, true, (80663/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,9, false⟩, [68, 94, 100, 106, 31, 40, 60], ⟨569, true, (22571/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [85, 94, 46, 107, 22, 97, 61], ⟨567, true, (56939/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,9, true⟩, [54, 28, 102, 46, 57, 60], ⟨69, true, (196151/1000000)⟩⟩]
def state103 : List Endpoint := [⟨69, true, (196151/1000000)⟩, ⟨567, true, (56939/500000)⟩, ⟨569, true, (22571/200000)⟩, ⟨345, true, (80663/500000)⟩, ⟨569, false, (52403/200000)⟩, ⟨28, true, (148597/1000000)⟩, ⟨689, true, (442909/1000000)⟩, ⟨189, true, (400303/1000000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [85, 9, 0, 47, 53, 95, 35], ⟨468, true, (139363/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [86, 95, 62, 19, 46, 82], ⟨78, false, (474159/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,9, false⟩, [87, 96, 63, 20, 21, 81], ⟨279, false, (289291/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [88, 97, 64, 21, 19, 40, 44], ⟨578, true, (183521/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,5, false⟩, [86, 0, 19, 28, 86], ⟨57, false, (162699/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,9, true⟩, [87, 1, 20, 29, 90, 47, 41], ⟨379, false, (205471/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [88, 2, 21, 30, 88], ⟨578, false, (297247/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [5, 34, 109, 110, 31, 23], ⟨56, true, (190011/1000000)⟩⟩]
def state104 : List Endpoint := [⟨56, true, (190011/1000000)⟩, ⟨578, false, (297247/1000000)⟩, ⟨379, false, (205471/1000000)⟩, ⟨57, false, (162699/500000)⟩, ⟨578, true, (183521/1000000)⟩, ⟨279, false, (289291/1000000)⟩, ⟨78, false, (474159/1000000)⟩, ⟨468, true, (139363/500000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def kept105 : List Endpoint := [⟨56, true, (190011/1000000)⟩, ⟨578, false, (297247/1000000)⟩, ⟨379, false, (205471/1000000)⟩, ⟨57, false, (162699/500000)⟩, ⟨578, true, (183521/1000000)⟩, ⟨279, false, (289291/1000000)⟩, ⟨78, false, (474159/1000000)⟩, ⟨468, true, (139363/500000)⟩, ⟨567, true, (56939/500000)⟩, ⟨569, true, (22571/200000)⟩, ⟨345, true, (80663/500000)⟩, ⟨569, false, (52403/200000)⟩, ⟨28, true, (148597/1000000)⟩, ⟨689, true, (442909/1000000)⟩, ⟨189, true, (400303/1000000)⟩, ⟨158, true, (438273/1000000)⟩, ⟨369, true, (204771/500000)⟩, ⟨289, true, (112523/200000)⟩, ⟨127, true, (18609/62500)⟩, ⟨249, true, (59851/125000)⟩, ⟨239, true, (517399/1000000)⟩, ⟨89, true, (75009/100000)⟩, ⟨78, true, (366577/1000000)⟩, ⟨14, true, (84349/250000)⟩, ⟨37, true, (5827/15625)⟩, ⟨789, true, (123597/1000000)⟩, ⟨479, true, (149789/1000000)⟩, ⟨157, true, (163807/1000000)⟩, ⟨57, true, (26459/125000)⟩, ⟨247, true, (170943/1000000)⟩, ⟨346, true, (583/2000)⟩, ⟨678, true, (180577/1000000)⟩, ⟨367, true, (177807/1000000)⟩, ⟨279, true, (39519/250000)⟩, ⟨256, true, (1793/15625)⟩, ⟨59, true, (23261/200000)⟩, ⟨389, true, (56137/500000)⟩, ⟨358, true, (6671/62500)⟩, ⟨357, true, (7449/50000)⟩, ⟨259, true, (149759/1000000)⟩, ⟨138, true, (6807/62500)⟩, ⟨38, true, (21169/200000)⟩, ⟨15, true, (120481/1000000)⟩, ⟨456, true, (363151/1000000)⟩, ⟨39, true, (147717/200000)⟩, ⟨357, false, (4214/15625)⟩, ⟨79, true, (64979/250000)⟩, ⟨179, true, (91853/500000)⟩, ⟨189, false, (69/100)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (23329/31250)⟩, ⟨235, false, (23329/31250)⟩, ⟨89, false, (109437/125000)⟩, ⟨58, false, (109437/125000)⟩, ⟨48, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked105 : references state104 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 39, 40, 42, 44, 45, 48, 51, 52, 53, 54, 57, 66, 67, 69, 70, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept105 := by decide +kernel

def steps105 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,9, true⟩, [6, 31, 74, 75, 46, 21], ⟨69, true, (198099/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [7, 32, 75, 76, 60, 46, 38], ⟨356, false, (112841/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,9, true⟩, [8, 33, 76, 77, 60, 4, 38], ⟨369, false, (527807/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,1, false⟩, [9, 34, 77, 78, 45, 30, 18], ⟨156, true, (191309/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [10, 35, 78, 79, 59, 5], ⟨568, false, (147591/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [11, 36, 79, 80, 81, 52, 19], ⟨169, true, (21383/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 7,8, false⟩, [12, 37, 80, 81, 12], ⟨678, false, (288159/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [61, 20, 6, 81, 48, 51], ⟨36, true, (51203/500000)⟩⟩]
def state105 : List Endpoint := [⟨36, true, (51203/500000)⟩, ⟨678, false, (288159/1000000)⟩, ⟨169, true, (21383/125000)⟩, ⟨568, false, (147591/250000)⟩, ⟨156, true, (191309/1000000)⟩, ⟨369, false, (527807/1000000)⟩, ⟨356, false, (112841/200000)⟩, ⟨69, true, (198099/1000000)⟩] ++ kept105
theorem checked105 : replayWithCorners facts clauses kept105 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [62, 33, 54, 30, 90, 81, 28], ⟨237, true, (270699/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [62, 47, 80, 0, 77, 25, 18], ⟨679, true, (139633/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [60, 73, 28, 39, 49, 74, 71], ⟨579, true, (19809/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [60, 5, 79, 81, 83, 30], ⟨246, true, (191583/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [61, 6, 80, 82, 85, 52, 48], ⟨368, true, (98747/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [10, 3, 79, 45, 23, 56, 77], ⟨457, true, (39669/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,9, true⟩, [9, 45, 18, 22, 49, 13, 35], ⟨79, true, (52797/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 3,5, true⟩, [10, 46, 19, 23, 13, 52], ⟨357, false, (262209/1000000)⟩⟩]
def state106 : List Endpoint := [⟨357, false, (262209/1000000)⟩, ⟨79, true, (52797/200000)⟩, ⟨457, true, (39669/250000)⟩, ⟨368, true, (98747/1000000)⟩, ⟨246, true, (191583/1000000)⟩, ⟨579, true, (19809/200000)⟩, ⟨679, true, (139633/1000000)⟩, ⟨237, true, (270699/1000000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 60, [91, 6], ⟨39, true, (739483/1000000)⟩⟩, ⟨.polynomial 63, [98, 96, 5], ⟨24, true, (377583/1000000)⟩⟩, ⟨.polynomial 64, [99, 18, 52], ⟨25, true, (397763/1000000)⟩⟩, ⟨.polynomial 1, [11, 98, 49], ⟨34, true, (243453/500000)⟩⟩, ⟨.polynomial 117, [44, 48, 58], ⟨35, true, (36679/50000)⟩⟩, ⟨.polynomial 65, [13, 96, 53], ⟨37, true, (373213/1000000)⟩⟩, ⟨.polynomial 66, [80, 7, 88], ⟨37, false, (48143/100000)⟩⟩, ⟨.polynomial 66, [81, 1, 89], ⟨79, false, (186101/500000)⟩⟩]
def state107 : List Endpoint := [⟨79, false, (186101/500000)⟩, ⟨37, false, (48143/100000)⟩, ⟨37, true, (373213/1000000)⟩, ⟨35, true, (36679/50000)⟩, ⟨34, true, (243453/500000)⟩, ⟨25, true, (397763/1000000)⟩, ⟨24, true, (377583/1000000)⟩, ⟨39, true, (739483/1000000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.polynomial 67, [102, 52, 10], ⟨45, true, (115837/250000)⟩⟩, ⟨.polynomial 69, [104, 99, 32], ⟨48, true, (232363/500000)⟩⟩, ⟨.polynomial 108, [54, 48, 30], ⟨58, true, (76177/100000)⟩⟩, ⟨.polynomial 121, [49, 12, 52], ⟨89, true, (754159/1000000)⟩⟩, ⟨.polynomial 73, [19, 61, 94], ⟨239, true, (20871/40000)⟩⟩, ⟨.polynomial 74, [63, 99, 25], ⟨125, true, (399061/1000000)⟩⟩, ⟨.polynomial 76, [100, 98, 24], ⟨129, true, (44633/125000)⟩⟩, ⟨.polynomial 112, [69, 63, 39], ⟨356, true, (88133/200000)⟩⟩]
def state108 : List Endpoint := [⟨356, true, (88133/200000)⟩, ⟨129, true, (44633/125000)⟩, ⟨125, true, (399061/1000000)⟩, ⟨239, true, (20871/40000)⟩, ⟨89, true, (754159/1000000)⟩, ⟨58, true, (76177/100000)⟩, ⟨48, true, (232363/500000)⟩, ⟨45, true, (115837/250000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def kept109 : List Endpoint := [⟨356, true, (88133/200000)⟩, ⟨129, true, (44633/125000)⟩, ⟨125, true, (399061/1000000)⟩, ⟨239, true, (20871/40000)⟩, ⟨89, true, (754159/1000000)⟩, ⟨58, true, (76177/100000)⟩, ⟨48, true, (232363/500000)⟩, ⟨45, true, (115837/250000)⟩, ⟨79, false, (186101/500000)⟩, ⟨37, false, (48143/100000)⟩, ⟨37, true, (373213/1000000)⟩, ⟨35, true, (36679/50000)⟩, ⟨34, true, (243453/500000)⟩, ⟨25, true, (397763/1000000)⟩, ⟨24, true, (377583/1000000)⟩, ⟨39, true, (739483/1000000)⟩, ⟨357, false, (262209/1000000)⟩, ⟨79, true, (52797/200000)⟩, ⟨457, true, (39669/250000)⟩, ⟨368, true, (98747/1000000)⟩, ⟨579, true, (19809/200000)⟩, ⟨679, true, (139633/1000000)⟩, ⟨237, true, (270699/1000000)⟩, ⟨36, true, (51203/500000)⟩, ⟨678, false, (288159/1000000)⟩, ⟨169, true, (21383/125000)⟩, ⟨369, false, (527807/1000000)⟩, ⟨57, false, (162699/500000)⟩, ⟨578, true, (183521/1000000)⟩, ⟨279, false, (289291/1000000)⟩, ⟨78, false, (474159/1000000)⟩, ⟨567, true, (56939/500000)⟩, ⟨345, true, (80663/500000)⟩, ⟨569, false, (52403/200000)⟩, ⟨28, true, (148597/1000000)⟩, ⟨289, true, (112523/200000)⟩, ⟨127, true, (18609/62500)⟩, ⟨78, true, (366577/1000000)⟩, ⟨14, true, (84349/250000)⟩, ⟨479, true, (149789/1000000)⟩, ⟨57, true, (26459/125000)⟩, ⟨247, true, (170943/1000000)⟩, ⟨678, true, (180577/1000000)⟩, ⟨59, true, (23261/200000)⟩, ⟨389, true, (56137/500000)⟩, ⟨38, true, (21169/200000)⟩, ⟨189, false, (69/100)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (23329/31250)⟩, ⟨89, false, (109437/125000)⟩, ⟨58, false, (109437/125000)⟩, ⟨48, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked109 : references state108 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 29, 35, 36, 37, 38, 40, 42, 43, 44, 49, 50, 54, 55, 58, 60, 61, 63, 67, 68, 73, 80, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept109 := by decide +kernel

def steps109 : List Step := [⟨.polynomial 77, [18, 58, 31], ⟨456, true, (182777/500000)⟩⟩, ⟨.polynomial 109, [59, 40, 22], ⟨469, true, (191211/500000)⟩⟩, ⟨.polynomial 125, [33, 30, 44], ⟨568, true, (59747/125000)⟩⟩, ⟨.polynomial 78, [26, 20, 18, 74, 12], ⟨69, true, (99501/500000)⟩⟩, ⟨.polynomial 79, [49, 0, 19, 74, 54], ⟨36, true, (10261/100000)⟩⟩, ⟨.polynomial 126, [76, 9, 75, 22, 35], ⟨69, true, (39939/200000)⟩⟩, ⟨.polynomial 80, [84, 50, 21, 75, 55], ⟨38, true, (106109/1000000)⟩⟩, ⟨.polynomial 119, [20, 27, 50, 74, 34], ⟨259, true, (154311/1000000)⟩⟩]
def state109 : List Endpoint := [⟨259, true, (154311/1000000)⟩, ⟨38, true, (106109/1000000)⟩, ⟨69, true, (39939/200000)⟩, ⟨36, true, (10261/100000)⟩, ⟨69, true, (99501/500000)⟩, ⟨568, true, (59747/125000)⟩, ⟨469, true, (191211/500000)⟩, ⟨456, true, (182777/500000)⟩] ++ kept109
theorem checked109 : replayWithCorners facts clauses kept109 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 11, [19, 68, 51, 40, 61], ⟨359, true, (63033/500000)⟩⟩, ⟨.polynomial 12, [14, 69, 52, 70, 62], ⟨589, true, (118349/1000000)⟩⟩, ⟨.polynomial 127, [81, 7, 80, 41, 34], ⟨56, true, (95507/500000)⟩⟩, ⟨.polynomial 104, [21, 31, 51, 73, 19], ⟨357, true, (152203/1000000)⟩⟩, ⟨.polynomial 15, [5, 73, 17, 75, 64], ⟨358, true, (26951/250000)⟩⟩, ⟨.polynomial 123, [85, 3, 17, 70, 59], ⟨59, true, (58799/500000)⟩⟩, ⟨.polynomial 111, [74, 39, 12, 71, 47], ⟨149, true, (39291/200000)⟩⟩, ⟨.polynomial 106, [82, 19, 35, 49, 7, 52, 66], ⟨279, true, (40383/250000)⟩⟩]
def state110 : List Endpoint := [⟨279, true, (40383/250000)⟩, ⟨149, true, (39291/200000)⟩, ⟨59, true, (58799/500000)⟩, ⟨358, true, (26951/250000)⟩, ⟨357, true, (152203/1000000)⟩, ⟨56, true, (95507/500000)⟩, ⟨589, true, (118349/1000000)⟩, ⟨359, true, (63033/500000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.polynomial 24, [54, 83, 75, 29, 90, 18, 64], ⟨17, true, (152873/1000000)⟩⟩, ⟨.polynomial 98, [74, 58, 2, 84, 77, 53, 46], ⟨145, true, (106913/500000)⟩⟩, ⟨.polynomial 28, [13, 2, 89, 21, 28, 82, 74], ⟨367, true, (22543/125000)⟩⟩, ⟨.polynomial 99, [92, 3, 90, 20, 2, 83, 75], ⟨167, true, (56417/500000)⟩⟩, ⟨.polynomial 29, [91, 55, 57, 84, 90, 4, 76], ⟨678, true, (183287/1000000)⟩⟩, ⟨.polynomial 128, [11, 33, 25, 53, 7, 84, 72], ⟨349, true, (217279/1000000)⟩⟩, ⟨.polynomial 115, [29, 41, 83, 17, 28, 22, 73], ⟨346, true, (18567/62500)⟩⟩, ⟨.polynomial 30, [37, 85, 97, 26, 99, 1, 77], ⟨247, true, (5377/31250)⟩⟩]
def state111 : List Endpoint := [⟨247, true, (5377/31250)⟩, ⟨346, true, (18567/62500)⟩, ⟨349, true, (217279/1000000)⟩, ⟨678, true, (183287/1000000)⟩, ⟨167, true, (56417/500000)⟩, ⟨367, true, (22543/125000)⟩, ⟨145, true, (106913/500000)⟩, ⟨17, true, (152873/1000000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def kept112 : List Endpoint := [⟨247, true, (5377/31250)⟩, ⟨346, true, (18567/62500)⟩, ⟨678, true, (183287/1000000)⟩, ⟨167, true, (56417/500000)⟩, ⟨367, true, (22543/125000)⟩, ⟨145, true, (106913/500000)⟩, ⟨279, true, (40383/250000)⟩, ⟨59, true, (58799/500000)⟩, ⟨358, true, (26951/250000)⟩, ⟨357, true, (152203/1000000)⟩, ⟨56, true, (95507/500000)⟩, ⟨589, true, (118349/1000000)⟩, ⟨359, true, (63033/500000)⟩, ⟨259, true, (154311/1000000)⟩, ⟨38, true, (106109/1000000)⟩, ⟨69, true, (39939/200000)⟩, ⟨36, true, (10261/100000)⟩, ⟨456, true, (182777/500000)⟩, ⟨129, true, (44633/125000)⟩, ⟨58, true, (76177/100000)⟩, ⟨48, true, (232363/500000)⟩, ⟨45, true, (115837/250000)⟩, ⟨37, true, (373213/1000000)⟩, ⟨34, true, (243453/500000)⟩, ⟨24, true, (377583/1000000)⟩, ⟨39, true, (739483/1000000)⟩, ⟨357, false, (262209/1000000)⟩, ⟨79, true, (52797/200000)⟩, ⟨457, true, (39669/250000)⟩, ⟨579, true, (19809/200000)⟩, ⟨679, true, (139633/1000000)⟩, ⟨237, true, (270699/1000000)⟩, ⟨369, false, (527807/1000000)⟩, ⟨578, true, (183521/1000000)⟩, ⟨567, true, (56939/500000)⟩, ⟨345, true, (80663/500000)⟩, ⟨78, true, (366577/1000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨89, false, (109437/125000)⟩, ⟨58, false, (109437/125000)⟩, ⟨39, false, (144102514793/171875000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked112 : references state111 [0, 1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 25, 29, 30, 31, 34, 36, 38, 39, 40, 41, 42, 44, 45, 46, 50, 52, 55, 56, 61, 71, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102] = some kept112 := by decide +kernel

def steps112 : List Step := [⟨.polynomial 101, [10, 48, 34, 25, 57, 12, 32], ⟨57, true, (107709/500000)⟩⟩, ⟨.polynomial 89, [24, 30, 36, 28, 22, 49, 42], ⟨479, true, (30579/200000)⟩⟩, ⟨.polynomial 37, [10, 29, 21, 50, 16, 31, 43], ⟨789, true, (62693/500000)⟩⟩, ⟨.polynomial 38, [65, 18, 53], ⟨29, true, (77139/200000)⟩⟩, ⟨.polynomial 129, [20, 64, 5], ⟨34, true, (246341/500000)⟩⟩, ⟨.polynomial 130, [27, 4, 14], ⟨35, true, (370417/500000)⟩⟩, ⟨.polynomial 39, [22, 63, 10], ⟨37, true, (187977/500000)⟩⟩, ⟨.polynomial 131, [66, 6, 35], ⟨45, true, (233547/500000)⟩⟩]
def state112 : List Endpoint := [⟨45, true, (233547/500000)⟩, ⟨37, true, (187977/500000)⟩, ⟨35, true, (370417/500000)⟩, ⟨34, true, (246341/500000)⟩, ⟨29, true, (77139/200000)⟩, ⟨789, true, (62693/500000)⟩, ⟨479, true, (30579/200000)⟩, ⟨57, true, (107709/500000)⟩] ++ kept112
theorem checked112 : replayWithCorners facts clauses kept112 steps112 = some state112 := by
  decide +kernel

def steps113 : List Step := [⟨.polynomial 43, [7, 44, 41], ⟨58, true, (191379/250000)⟩⟩, ⟨.polynomial 44, [66, 65, 11], ⟨78, true, (369287/1000000)⟩⟩, ⟨.polynomial 120, [0, 37, 7], ⟨89, true, (379329/500000)⟩⟩, ⟨.polynomial 45, [42, 64, 20], ⟨235, true, (257951/500000)⟩⟩, ⟨.polynomial 46, [43, 18, 60], ⟨239, true, (525231/1000000)⟩⟩, ⟨.polynomial 132, [13, 66, 41], ⟨245, true, (21187/50000)⟩⟩, ⟨.polynomial 90, [66, 65, 17], ⟨127, true, (149417/500000)⟩⟩, ⟨.polynomial 133, [59, 13, 45], ⟨469, true, (48191/125000)⟩⟩]
def state113 : List Endpoint := [⟨469, true, (48191/125000)⟩, ⟨127, true, (149417/500000)⟩, ⟨245, true, (21187/50000)⟩, ⟨239, true, (525231/1000000)⟩, ⟨235, true, (257951/500000)⟩, ⟨89, true, (379329/500000)⟩, ⟨78, true, (369287/1000000)⟩, ⟨58, true, (191379/250000)⟩] ++ state112
theorem checked113 : replayWithCorners facts clauses state112 steps113 = some state113 := by
  decide +kernel

def steps114 : List Step := [⟨.polynomial 54, [18, 46, 13], ⟨689, true, (224153/500000)⟩⟩, ⟨.polynomial 134, [22], ⟨134, false, (393087/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [60, 68, 33, 80, 17, 71, 47], ⟨567, true, (114587/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [60, 28, 18, 12, 39, 68, 66], ⟨478, true, (157601/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,8, true⟩, [60, 68, 47, 13, 34, 58], ⟨78, false, (469313/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [61, 69, 48, 14, 12, 29, 32], ⟨578, true, (11593/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [61, 0, 12, 21, 61], ⟨578, false, (290791/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [2, 25, 79, 80, 22, 14], ⟨56, true, (194383/1000000)⟩⟩]
def state114 : List Endpoint := [⟨56, true, (194383/1000000)⟩, ⟨578, false, (290791/1000000)⟩, ⟨578, true, (11593/62500)⟩, ⟨78, false, (469313/1000000)⟩, ⟨478, true, (157601/1000000)⟩, ⟨567, true, (114587/1000000)⟩, ⟨134, false, (393087/500000)⟩, ⟨689, true, (224153/500000)⟩] ++ state113
theorem checked114 : replayWithCorners facts clauses state113 steps114 = some state114 := by
  decide +kernel

def steps115 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,9, true⟩, [3, 26, 80, 81, 51, 13], ⟨69, true, (25331/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [4, 27, 81, 82, 66, 51, 33], ⟨356, false, (139823/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [5, 28, 82, 83, 65, 3], ⟨568, false, (29307/50000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [65, 10, 2, 83, 90, 82, 14], ⟨236, true, (138913/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [65, 73, 13, 28, 41, 74, 71], ⟨579, true, (99529/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,9, true⟩, [2, 31, 7, 10, 36, 4, 18], ⟨79, true, (67459/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 3,5, true⟩, [3, 32, 8, 11, 4, 38], ⟨357, false, (253987/1000000)⟩⟩]
def state115 : List Endpoint := [⟨357, false, (253987/1000000)⟩, ⟨79, true, (67459/250000)⟩, ⟨579, true, (99529/1000000)⟩, ⟨236, true, (138913/1000000)⟩, ⟨568, false, (29307/50000)⟩, ⟨356, false, (139823/250000)⟩, ⟨69, true, (25331/125000)⟩] ++ state114
theorem checked115 : replayWithCorners facts clauses state114 steps115 = some state115 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-77139/200000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-246341/500000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-370417/500000),[])]
def factor4 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-739483/1000000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-232363/500000),[])]
def factor6 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-191379/250000),[])]
def factor7 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-379329/500000),[])]
def factor8 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2]), (-1,[1]), ((-257951/500000),[])]
def factor10 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-525231/1000000),[])]
def factor11 : Polynomial := [((28813/50000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor12 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347/500),[])]
def factor13 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-44633/125000),[])]
def factor14 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((393087/500000),[])]
def factor16 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-63033/500000),[])]
def factor17 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((317223/500000),[]), (1,[3, 6])]
def factor19 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-194383/1000000),[])]
def factor21 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-279/1000),[])]
def factor22 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-157601/1000000),[])]
def factor23 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-107709/500000),[])]
def factor24 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-152203/1000000),[])]
def factor29 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-187977/500000),[])]
def factor31 : Polynomial := [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12]), ((-48191/125000),[])]
def factor32 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-369287/1000000),[])]
def factor33 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-25331/125000),[])]
def factor34 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-67459/250000),[])]
def factor35 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor36 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[5]),(-1,[3])]
def factor38 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor43 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor44 : Polynomial := [(-1,[6]), (1,[1])]
def factor45 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation46
def rel : Relation := Relation.quad (0,2,7,5) [6] false
end CoordinateRelation46
def factor46 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (-1,[4, 9]), (1,[0, 4]), (1,[8]), ((-449/1000),[])]
def factor47 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-377583/1000000),[])]
def factor48 : Polynomial := [((266453/500000),[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])]
def factor49 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-154311/1000000),[])]
def factor50 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((907/1000),[]), (1,[3, 12])]
def factor51 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6]), ((-93/1000),[])]
def factor52 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-138913/1000000),[])]
def factor53 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-99529/1000000),[])]
def factor54 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor55 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((253987/1000000),[])]
def factor56 : Polynomial := [(1,[9]), (-1,[7]), ((-93/458),[])]
namespace CoordinateRelation57
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,9,0)]), (-1,[(9,6,7)]), (-1,[(0,6,7)])]
end CoordinateRelation57
def factor57 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), (-2,[6, 9]), (1,[0, 6]), (2,[7, 8]), (-1,[0, 8]), (-1,[8, 13]), (1,[6, 13]), (1,[9, 12]), (-1,[7, 12]), ((-10137/20000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48, factor49, factor50, factor51, factor52, factor53, factor54, factor55, factor56, factor57]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state115, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (77139/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((77139/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨34, true, (246341/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((246341/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (370417/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((370417/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (739483/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((739483/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (232363/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((232363/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (191379/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((191379/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (379329/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((379329/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (257951/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((257951/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (525231/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((525231/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, true, (21187/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((21187/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (44633/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((44633/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (393087/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((393087/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (63033/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((63033/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨456, true, (182777/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((182777/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (194383/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((194383/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨27, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (157601/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((157601/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (107709/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((107709/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (152203/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((152203/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (187977/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((187977/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨469, true, (48191/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,9) false hs (by decide) (by decide +kernel)
    change (((48191/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (369287/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((369287/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (25331/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((25331/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (67459/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((67459/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,7,5) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation46.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation46.rel.index facts true).getD [] = (CoordinateRelation46.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation46.rel.terms) hs (by decide +kernel) hr
    unfold factor46
    norm_num [CoordinateRelation46.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨24, true, (377583/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((377583/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor47
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨45, true, (233547/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change (((233547/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,5)) at he
    rw [← hsg] at he
    unfold factor48
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (154311/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((154311/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor49
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
    rw [← hsg] at he
    unfold factor50
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨26, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,6)) at he
    rw [← hsg] at he
    unfold factor51
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (138913/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((138913/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor52
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (99529/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((99529/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor53
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor54
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, false, (253987/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((253987/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor55
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).2
    unfold factor56
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation57.terms (by
      have hS := p.triangle_spread (i := 2) (j := 6) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 9) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 9) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 9) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [CoordinateRelation57.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation57.terms) hs (by decide +kernel) hr
    unfold factor57
    norm_num [CoordinateRelation57.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((241547/1000000),(187801/500000)), ((64803/250000),(151747/500000)), ((784443/1000000),(840231/1000000)), ((5933/10000),(689779/1000000)), ((43623/62500),(738227/1000000)), ((641657/1000000),(689779/1000000)), ((245841/1000000),(151747/500000)), ((248189/1000000),(461/1250)), ((582029/1000000),(603117/1000000)), ((261897/500000),(35741/62500)), ((471457/500000),1), ((156051/1000000),(289103/1000000)), ((438441/1000000),(4787/10000)), ((956821/1000000),1)]

def box0 : Box := [((3893/31250),(227023/500000)), ((15181/100000),(105231/200000)), ((381403/500000),(54737/62500)), ((58923/100000),(436601/500000)), ((213511/500000),(54737/62500)), ((106211/200000),(436601/500000)), ((8079/62500),(57711/125000)), ((6797/31250),(288593/500000)), ((175471/500000),(220/251)), ((5257/12500),(390121/500000)), ((705677/1000000),1), ((15563/125000),(268633/500000)), ((71183/500000),(31657/55000)), ((443531/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(3893/31250)⟩, ⟨1,1,true,(15181/100000)⟩, ⟨2,3,true,(440709/1000000)⟩, ⟨3,2,true,(114921/200000)⟩, ⟨4,0,false,(227023/500000)⟩, ⟨4,2,true,(381403/500000)⟩, ⟨4,13,true,(443531/500000)⟩, ⟨5,3,true,(58923/100000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((3893/31250),(199897/500000)), ((15181/100000),(350561/1000000)), ((381403/500000),(54737/62500)), ((58923/100000),(436601/500000)), ((213511/500000),(872157/1000000)), ((106211/200000),(436601/500000)), ((8079/62500),(57711/125000)), ((6797/31250),(288593/500000)), ((175471/500000),(220/251)), ((5257/12500),(390121/500000)), ((873527/1000000),1), ((16057/125000),(381959/1000000)), ((71183/500000),(31657/55000)), ((443531/500000),1)]
def cutGroup1 : List Cut := [⟨5,11,false,(102119/250000)⟩, ⟨6,10,true,(873527/1000000)⟩, ⟨6,11,false,(381959/1000000)⟩, ⟨7,0,false,(199897/500000)⟩, ⟨8,11,true,(16057/125000)⟩, ⟨9,1,false,(35989/100000)⟩, ⟨10,1,false,(350561/1000000)⟩, ⟨11,4,false,(872157/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((3893/31250),(199897/500000)), ((15181/100000),(350561/1000000)), ((381403/500000),(437563/500000)), ((58923/100000),(168983/200000)), ((58893/100000),(872157/1000000)), ((149317/250000),(819119/1000000)), ((8079/62500),(57711/125000)), ((6797/31250),(288593/500000)), ((175471/500000),(220/251)), ((5257/12500),(390121/500000)), ((904203/1000000),1), ((16057/125000),(381959/1000000)), ((44751/125000),(31657/55000)), ((443531/500000),1)]
def cutGroup2 : List Cut := [⟨12,5,true,(149317/250000)⟩, ⟨13,12,true,(44751/125000)⟩, ⟨14,2,false,(437563/500000)⟩, ⟨14,10,true,(904203/1000000)⟩, ⟨15,3,false,(168983/200000)⟩, ⟨16,4,true,(217143/500000)⟩, ⟨17,4,true,(58893/100000)⟩, ⟨17,5,false,(819119/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((3893/31250),(199897/500000)), ((15181/100000),(350561/1000000)), ((381403/500000),(437563/500000)), ((58923/100000),(168983/200000)), ((58893/100000),(872157/1000000)), ((149317/250000),(819119/1000000)), ((1339/10000),(57711/125000)), ((43619/200000),(540261/1000000)), ((189641/500000),(195007/250000)), ((5257/12500),(746241/1000000)), ((904203/1000000),1), ((16057/125000),(381959/1000000)), ((44751/125000),(31657/55000)), ((443531/500000),1)]
def cutGroup3 : List Cut := [⟨18,7,false,(570057/1000000)⟩, ⟨19,6,true,(1339/10000)⟩, ⟨20,7,false,(540261/1000000)⟩, ⟨21,8,true,(182131/500000)⟩, ⟨22,8,false,(195007/250000)⟩, ⟨23,8,true,(189641/500000)⟩, ⟨24,9,false,(746241/1000000)⟩, ⟨25,7,true,(43619/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((3893/31250),(199897/500000)), ((15181/100000),(350561/1000000)), ((381403/500000),(437563/500000)), ((58923/100000),(168983/200000)), ((58893/100000),(872157/1000000)), ((149317/250000),(819119/1000000)), ((82609/500000),(382769/1000000)), ((43619/200000),(61813/125000)), ((189641/500000),(13123/20000)), ((247667/500000),(746241/1000000)), ((904203/1000000),1), ((16057/125000),(381959/1000000)), ((44751/125000),(31657/55000)), ((443531/500000),1)]
def cutGroup4 : List Cut := [⟨26,6,true,(82609/500000)⟩, ⟨27,6,false,(382769/1000000)⟩, ⟨28,8,false,(28867/40000)⟩, ⟨29,8,false,(13123/20000)⟩, ⟨30,9,true,(460771/1000000)⟩, ⟨31,7,false,(130709/250000)⟩, ⟨32,9,true,(247667/500000)⟩, ⟨33,7,false,(61813/125000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((64287/500000),(199897/500000)), ((15181/100000),(350561/1000000)), ((381403/500000),(216331/250000)), ((58923/100000),(819119/1000000)), ((58893/100000),(216331/250000)), ((149317/250000),(819119/1000000)), ((82609/500000),(382769/1000000)), ((43619/200000),(477173/1000000)), ((46133/100000),(13123/20000)), ((247667/500000),(746241/1000000)), ((904203/1000000),1), ((64287/500000),(381959/1000000)), ((44751/125000),(31657/55000)), ((443531/500000),1)]
def cutGroup5 : List Cut := [⟨34,8,true,(459857/1000000)⟩, ⟨35,7,false,(477173/1000000)⟩, ⟨36,8,true,(46133/100000)⟩, ⟨37,3,false,(819119/1000000)⟩, ⟨38,0,true,(64287/500000)⟩, ⟨39,11,true,(64287/500000)⟩, ⟨40,2,false,(216331/250000)⟩, ⟨41,4,false,(216331/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((1757/12500),(199897/500000)), ((82609/500000),(350561/1000000)), ((381403/500000),(216331/250000)), ((58923/100000),(816683/1000000)), ((58923/100000),(216331/250000)), ((149317/250000),(816683/1000000)), ((82609/500000),(350561/1000000)), ((43619/200000),(477173/1000000)), ((235901/500000),(13123/20000)), ((247667/500000),(746241/1000000)), ((904203/1000000),1), ((64287/500000),(381959/1000000)), ((44751/125000),(31657/55000)), ((443531/500000),1)]
def cutGroup6 : List Cut := [⟨42,3,false,(816683/1000000)⟩, ⟨43,5,false,(816683/1000000)⟩, ⟨44,1,true,(82609/500000)⟩, ⟨44,6,false,(350561/1000000)⟩, ⟨45,4,true,(58923/100000)⟩, ⟨46,8,true,(235901/500000)⟩, ⟨0,0,true,(132837/1000000)⟩, ⟨47,0,true,(1757/12500)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((19517/125000),(199897/500000)), ((64803/250000),(350561/1000000)), ((48113/62500),(216331/250000)), ((5933/10000),(816683/1000000)), ((58923/100000),(216331/250000)), ((149317/250000),(816683/1000000)), ((82609/500000),(350561/1000000)), ((43619/200000),(477173/1000000)), ((235901/500000),(13123/20000)), ((247667/500000),(746241/1000000)), ((904203/1000000),1), ((64287/500000),(289103/1000000)), ((438441/1000000),(31657/55000)), ((906853/1000000),1)]
def cutGroup7 : List Cut := [⟨1,0,true,(19517/125000)⟩, ⟨1,1,true,(64803/250000)⟩, ⟨1,12,true,(438441/1000000)⟩, ⟨4,2,true,(48113/62500)⟩, ⟨4,13,true,(906853/1000000)⟩, ⟨5,3,true,(5933/10000)⟩, ⟨5,11,false,(351957/1000000)⟩, ⟨6,11,false,(289103/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((19517/125000),(15771/40000)), ((64803/250000),(340093/1000000)), ((784443/1000000),(216331/250000)), ((5933/10000),(198891/250000)), ((58923/100000),(861851/1000000)), ((149317/250000),(816683/1000000)), ((82609/500000),(350561/1000000)), ((43619/200000),(477173/1000000)), ((235901/500000),(13123/20000)), ((247667/500000),(746241/1000000)), ((904203/1000000),1), ((38359/250000),(289103/1000000)), ((438441/1000000),(31657/55000)), ((906853/1000000),1)]
def cutGroup8 : List Cut := [⟨7,0,false,(15771/40000)⟩, ⟨48,3,false,(198891/250000)⟩, ⟨48,4,false,(861851/1000000)⟩, ⟨8,11,true,(38359/250000)⟩, ⟨9,1,false,(174711/500000)⟩, ⟨9,2,true,(387557/500000)⟩, ⟨10,1,false,(340093/1000000)⟩, ⟨10,2,true,(784443/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((19517/125000),(15771/40000)), ((64803/250000),(340093/1000000)), ((784443/1000000),(85517/100000)), ((5933/10000),(198069/250000)), ((43623/62500),(793593/1000000)), ((641657/1000000),(738141/1000000)), ((82609/500000),(350561/1000000)), ((43619/200000),(477173/1000000)), ((235901/500000),(13123/20000)), ((247667/500000),(746241/1000000)), ((471457/500000),1), ((38359/250000),(289103/1000000)), ((438441/1000000),(31657/55000)), ((906853/1000000),1)]
def cutGroup9 : List Cut := [⟨11,4,false,(793593/1000000)⟩, ⟨12,5,true,(641657/1000000)⟩, ⟨49,4,true,(37047/62500)⟩, ⟨14,2,false,(85517/100000)⟩, ⟨14,10,true,(471457/500000)⟩, ⟨50,3,false,(198069/250000)⟩, ⟨17,4,true,(43623/62500)⟩, ⟨17,5,false,(738141/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((19517/125000),(15771/40000)), ((64803/250000),(340093/1000000)), ((784443/1000000),(85517/100000)), ((5933/10000),(37431/50000)), ((43623/62500),(793593/1000000)), ((641657/1000000),(738141/1000000)), ((82609/500000),(350561/1000000)), ((233091/1000000),(52501/125000)), ((94417/200000),(13123/20000)), ((247667/500000),(719757/1000000)), ((471457/500000),1), ((38359/250000),(289103/1000000)), ((438441/1000000),(267033/500000)), ((956821/1000000),1)]
def cutGroup10 : List Cut := [⟨17,12,false,(267033/500000)⟩, ⟨17,13,true,(956821/1000000)⟩, ⟨51,7,true,(219833/1000000)⟩, ⟨52,7,true,(233091/1000000)⟩, ⟨18,3,false,(37431/50000)⟩, ⟨20,7,false,(52501/125000)⟩, ⟨53,9,false,(719757/1000000)⟩, ⟨23,8,true,(94417/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((19517/125000),(47173/125000)), ((64803/250000),(340093/1000000)), ((784443/1000000),(85517/100000)), ((5933/10000),(37431/50000)), ((43623/62500),(793593/1000000)), ((641657/1000000),(738141/1000000)), ((245841/1000000),(323107/1000000)), ((248189/1000000),(97969/250000)), ((59259/125000),(13123/20000)), ((247667/500000),(652017/1000000)), ((471457/500000),1), ((38359/250000),(289103/1000000)), ((438441/1000000),(267033/500000)), ((956821/1000000),1)]
def cutGroup11 : List Cut := [⟨23,9,false,(655073/1000000)⟩, ⟨54,7,false,(97969/250000)⟩, ⟨24,9,false,(652017/1000000)⟩, ⟨25,0,false,(47173/125000)⟩, ⟨25,7,true,(248189/1000000)⟩, ⟨26,6,true,(245841/1000000)⟩, ⟨27,6,false,(323107/1000000)⟩, ⟨55,8,true,(59259/125000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((19517/125000),(47173/125000)), ((64803/250000),(151747/500000)), ((784443/1000000),(85517/100000)), ((5933/10000),(37431/50000)), ((43623/62500),(738227/1000000)), ((641657/1000000),(738141/1000000)), ((245841/1000000),(323107/1000000)), ((248189/1000000),(18731/50000)), ((582029/1000000),(603117/1000000)), ((261897/500000),(35741/62500)), ((471457/500000),1), ((38359/250000),(289103/1000000)), ((438441/1000000),(267033/500000)), ((956821/1000000),1)]
def cutGroup12 : List Cut := [⟨29,8,false,(603117/1000000)⟩, ⟨32,9,true,(261897/500000)⟩, ⟨33,7,false,(18731/50000)⟩, ⟨34,8,true,(7981/15625)⟩, ⟨36,1,false,(151747/500000)⟩, ⟨36,4,false,(738227/1000000)⟩, ⟨36,8,true,(582029/1000000)⟩, ⟨36,9,false,(35741/62500)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((19517/125000),(47173/125000)), ((64803/250000),(151747/500000)), ((784443/1000000),(840231/1000000)), ((5933/10000),(689779/1000000)), ((43623/62500),(738227/1000000)), ((641657/1000000),(689779/1000000)), ((245841/1000000),(323107/1000000)), ((248189/1000000),(461/1250)), ((582029/1000000),(603117/1000000)), ((261897/500000),(35741/62500)), ((471457/500000),1), ((156051/1000000),(289103/1000000)), ((438441/1000000),(4787/10000)), ((956821/1000000),1)]
def cutGroup13 : List Cut := [⟨37,3,false,(738141/1000000)⟩, ⟨39,11,true,(156051/1000000)⟩, ⟨40,2,false,(840231/1000000)⟩, ⟨42,3,false,(689779/1000000)⟩, ⟨42,12,false,(254779/500000)⟩, ⟨43,5,false,(689779/1000000)⟩, ⟨43,12,false,(4787/10000)⟩, ⟨56,7,false,(461/1250)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def cutGroup14 : List Cut := [⟨44,6,false,(151747/500000)⟩, ⟨57,0,false,(187801/500000)⟩, ⟨0,0,true,(160063/1000000)⟩, ⟨47,0,true,(241547/1000000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state115, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state115, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor1.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor1 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hHQR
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
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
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
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hkept88 := retain_endpoints hstate87 retainChecked88
  have hstate88 := replayWithCorners_sound hs hx hr hkept88 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hkept92 := retain_endpoints hstate91 retainChecked92
  have hstate92 := replayWithCorners_sound hs hx hr hkept92 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hkept96 := retain_endpoints hstate95 retainChecked96
  have hstate96 := replayWithCorners_sound hs hx hr hkept96 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hkept101 := retain_endpoints hstate100 retainChecked101
  have hstate101 := replayWithCorners_sound hs hx hr hkept101 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hkept105 := retain_endpoints hstate104 retainChecked105
  have hstate105 := replayWithCorners_sound hs hx hr hkept105 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hkept109 := retain_endpoints hstate108 retainChecked109
  have hstate109 := replayWithCorners_sound hs hx hr hkept109 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hkept112 := retain_endpoints hstate111 retainChecked112
  have hstate112 := replayWithCorners_sound hs hx hr hkept112 checked112
  have hstate113 := replayWithCorners_sound hs hx hr hstate112 checked113
  have hstate114 := replayWithCorners_sound hs hx hr hstate113 checked114
  have hstate115 := replayWithCorners_sound hs hx hr hstate114 checked115
  exact coordinate_false p hbox hs hstate115


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : False := by
  have hbox := BoundsRppmmm.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rppmmmpmm
