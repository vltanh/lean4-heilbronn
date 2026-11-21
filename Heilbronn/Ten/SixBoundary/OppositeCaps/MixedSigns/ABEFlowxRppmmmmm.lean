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

/-! The scalar contradiction of the AB/EF route Rppmmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rppmmmmm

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

def facts : List SFact := [Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,9,8) true, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (5,6,2) true, Bracket.fact (6,9,0) true, Bracket.fact (1,7,8) false, Bracket.fact (6,8,1) true, Bracket.fact (4,6,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,2,8) true, Bracket.fact (7,2,5) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) false hFQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩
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
  let tb14 := (Bracket.fact (1,7,8) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,8) true) :: tb6
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 5, .central true, .hull 2, false, true⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .hull 6, .central true, .hull 2, false, true⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨3, .hull 4, .central true, .hull 2, false, false⟩]) ht6 (by rfl)
  let tb21 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,8) true) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,6,2) true) :: (Bracket.fact (6,9,0) true) :: tb14
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .hull 3, .central true, .hull 2, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht14 (by rfl)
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
  have hf22 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht22 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht22 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb23 := (Bracket.fact (0,4,6) false) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  exact ht23

def seeds : List Endpoint := [⟨157, false, (1593216623713/3137500000000)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨148, false, (374349/500000)⟩, ⟨146, false, (327849/500000)⟩, ⟨458, false, (233153525199/500000000000)⟩, ⟨145, false, (34992459947/62500000000)⟩, ⟨349, false, (50509331583/62500000000)⟩, ⟨134, false, (436601/500000)⟩, ⟨345, false, (34974194801/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨128, false, (6482637257/7812500000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (10185464729/15625000000)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨18, false, (374349/500000)⟩, ⟨14, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (1072581290171/1568750000000)⟩, ⟨13, false, (20490741213/31250000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨34, false, (5208095073/6250000000)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨27, false, (3031500395173/5020000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (63399/500000)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (8247685593/62500000000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (28738987469/100000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (7411619961/15625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,7) true (1593216623713/3137500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 5 1 7 true
              [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8])] ((1593216623713/3137500000000))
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
    cap_seed hs (4,1,8) true (374349/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((374349/500000))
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
    cap_seed hs (4,5,8) true (233153525199/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((233153525199/500000000000))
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
    cap_seed hs (0,2,7) true (3031500395173/5020000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((3031500395173/5020000000000))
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
    floor_seed hs (4,5,1) true (63399/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-63399/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,3,5) true (7411619961/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-7411619961/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(1,[345, 157]), (-1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,4,8,9⟩
def clause : Clause := [[(1,[124, 189]), (-1,[128, 149]), (-1,[129, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 4 2 5 1 6
def clause : Clause := [[(-1,[125, 46]), (1,[156, 24]), (-1,[126, 45]), (-1,[256, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 4 2 1 6 9
def clause : Clause := [[(-1,[126, 349]), (-1,[169, 234]), (-1,[269, 134]), (1,[129, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (1,[17, 345]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (-1,[479, 35]), (1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(-1,[146, 357]), (1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 9 4 5 7 8
def clause : Clause := [[(-1,[457, 389]), (-1,[578, 349]), (-1,[478, 359]), (1,[458, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (-1,[134, 256]), (1,[124, 356]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 5 6 2 4 1 8
def clause : Clause := [[(1,[124, 568]), (-1,[148, 256]), (-1,[128, 456]), (-1,[248, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 5 7 2 4 1 8
def clause : Clause := [[(-1,[124, 578]), (1,[148, 257]), (-1,[128, 457]), (-1,[248, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 5 8 4 6 7 9
def clause : Clause := [[(-1,[467, 589]), (1,[679, 458]), (-1,[479, 568]), (-1,[469, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (-1,[134, 267]), (1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 9 2 4 1 8
def clause : Clause := [[(1,[124, 689]), (-1,[148, 269]), (-1,[128, 469]), (-1,[248, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 8 3 4 5 1
def clause : Clause := [[(1,[345, 178]), (-1,[145, 378]), (-1,[135, 478]), (-1,[134, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 8 3 4 5 6
def clause : Clause := [[(1,[345, 678]), (-1,[456, 378]), (-1,[356, 478]), (-1,[346, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 9 2 4 1 8
def clause : Clause := [[(-1,[124, 789]), (1,[148, 279]), (-1,[128, 479]), (-1,[248, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 8 9 2 3 4 1
def clause : Clause := [[(-1,[234, 189]), (1,[134, 289]), (-1,[124, 389]), (-1,[123, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (2,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (1,9,5,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (1,3,8,7,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := earSupportTerms (1,2,3,8,4) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := earSupportTerms (4,8,3,2,1) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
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
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨6,0,3,4,1⟩
def clause : Clause := [[(-1,[36, 146]), (-1,[46, 136]), (1,[16, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨6,0,4,1,8⟩
def clause : Clause := [[(-1,[46, 168]), (1,[16, 468]), (-1,[68, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 0 4 3 1 6 8
def clause : Clause := [[(-1,[136, 48]), (1,[168, 34]), (-1,[368, 14]), (-1,[138, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 0 4 5 7 8 9
def clause : Clause := [[(-1,[578, 49]), (1,[789, 45]), (-1,[589, 47]), (-1,[579, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 2 4 5 1 7 8
def clause : Clause := [[(-1,[157, 248]), (1,[178, 245]), (-1,[578, 124]), (-1,[158, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (-1,[469, 12]), (1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(-1,[14]), (1,[16]), (-1,[46]), (1,[146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.supportPent (7,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C87

namespace C88
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨4,0,1,7,8⟩
def clause : Clause := [[(1,[14, 478]), (-1,[47, 148]), (-1,[48, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,7,2) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,3,8,7,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C53.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C54.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C55.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 1 2 3 8 4 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,2,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,3,8) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 4 8 3 2 1 false (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C58.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C87.terms (by
      have h := p.upper_area.1
      norm_num [C87.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [83, 80, 55], ⟨34, true, (158981/500000)⟩⟩, ⟨.polynomial 1, [70, 67, 69, 68, 11], ⟨234, true, (27263/250000)⟩⟩, ⟨.polynomial 2, [69, 60, 67, 64, 11], ⟨246, true, (158943/1000000)⟩⟩, ⟨.polynomial 3, [87, 52, 86, 55, 24], ⟨356, true, (64871/500000)⟩⟩, ⟨.polynomial 4, [2, 56, 73, 61, 11], ⟨235, true, (72073/500000)⟩⟩, ⟨.polynomial 5, [74, 59, 73, 61, 21], ⟨138, true, (51297/500000)⟩⟩, ⟨.polynomial 6, [5, 46, 85, 62, 24], ⟨347, true, (18833/200000)⟩⟩, ⟨.polynomial 7, [5, 46, 74, 61, 14], ⟨248, true, (108757/1000000)⟩⟩]
def state0 : List Endpoint := [⟨248, true, (108757/1000000)⟩, ⟨347, true, (18833/200000)⟩, ⟨138, true, (51297/500000)⟩, ⟨235, true, (72073/500000)⟩, ⟨356, true, (64871/500000)⟩, ⟨246, true, (158943/1000000)⟩, ⟨234, true, (27263/250000)⟩, ⟨34, true, (158981/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [75, 51, 0, 54, 22], ⟨148, true, (300603/1000000)⟩⟩, ⟨.polynomial 9, [76, 47, 6, 49, 12], ⟨247, true, (4839/40000)⟩⟩, ⟨.polynomial 10, [62, 54, 61, 56, 18], ⟨157, true, (94267/1000000)⟩⟩, ⟨.polynomial 11, [68, 44, 63, 53, 16], ⟨359, true, (119499/1000000)⟩⟩, ⟨.polynomial 12, [79, 45, 72, 58, 23], ⟨149, true, (30043/250000)⟩⟩, ⟨.polynomial 13, [74, 0, 73, 4, 26], ⟨189, true, (134443/1000000)⟩⟩, ⟨.polynomial 14, [79, 47, 74, 56, 15], ⟨259, true, (12269/125000)⟩⟩, ⟨.polynomial 15, [79, 95, 77, 97, 78, 96, 41], ⟨156, true, (113943/1000000)⟩⟩]
def state1 : List Endpoint := [⟨156, true, (113943/1000000)⟩, ⟨259, true, (12269/125000)⟩, ⟨189, true, (134443/1000000)⟩, ⟨149, true, (30043/250000)⟩, ⟨359, true, (119499/1000000)⟩, ⟨157, true, (94267/1000000)⟩, ⟨247, true, (4839/40000)⟩, ⟨148, true, (300603/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [78, 94, 74, 97, 76, 96, 42], ⟨169, true, (112813/1000000)⟩⟩, ⟨.polynomial 17, [79, 70, 0, 15, 75, 73, 26], ⟨346, true, (3477/25000)⟩⟩, ⟨.polynomial 18, [99, 69, 58, 102, 97, 70, 26], ⟨17, true, (39679/200000)⟩⟩, ⟨.polynomial 19, [98, 7, 54, 103, 97, 70, 27], ⟨79, true, (145061/1000000)⟩⟩, ⟨.polynomial 20, [61, 71, 58, 72, 60, 16, 28], ⟨167, true, (35281/250000)⟩⟩, ⟨.polynomial 21, [65, 68, 53, 74, 57, 9, 25], ⟨379, true, (12253/125000)⟩⟩, ⟨.polynomial 22, [20, 6, 78, 85, 91, 67, 35], ⟨356, true, (150249/1000000)⟩⟩, ⟨.polynomial 23, [14, 86, 84, 68, 15, 7, 36], ⟨568, true, (135351/1000000)⟩⟩]
def state2 : List Endpoint := [⟨568, true, (135351/1000000)⟩, ⟨356, true, (150249/1000000)⟩, ⟨379, true, (12253/125000)⟩, ⟨167, true, (35281/250000)⟩, ⟨79, true, (145061/1000000)⟩, ⟨17, true, (39679/200000)⟩, ⟨346, true, (3477/25000)⟩, ⟨169, true, (112813/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [91, 56, 85, 68, 16, 13, 26], ⟨257, true, (26911/200000)⟩⟩, ⟨.polynomial 25, [92, 56, 12, 0, 85, 69, 37], ⟨157, true, (24657/200000)⟩⟩, ⟨.polynomial 26, [64, 56, 61, 2, 63, 58, 30], ⟨679, true, (20237/200000)⟩⟩, ⟨.polynomial 27, [25, 6, 83, 86, 96, 65, 40], ⟨367, true, (47107/500000)⟩⟩, ⟨.polynomial 28, [19, 86, 89, 65, 20, 11, 41], ⟨689, true, (13521/100000)⟩⟩, ⟨.polynomial 29, [75, 77, 81, 65, 85, 61, 37], ⟨178, true, (41853/250000)⟩⟩, ⟨.polynomial 30, [75, 78, 7, 66, 12, 62, 38], ⟨678, true, (23613/250000)⟩⟩, ⟨.polynomial 31, [98, 58, 92, 66, 23, 59, 33], ⟨279, true, (134371/1000000)⟩⟩]
def state3 : List Endpoint := [⟨279, true, (134371/1000000)⟩, ⟨678, true, (23613/250000)⟩, ⟨178, true, (41853/250000)⟩, ⟨689, true, (13521/100000)⟩, ⟨367, true, (47107/500000)⟩, ⟨679, true, (20237/200000)⟩, ⟨157, true, (24657/200000)⟩, ⟨257, true, (26911/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [30, 18, 99, 79, 101, 66, 39], ⟨289, true, (22481/125000)⟩⟩, ⟨.polynomial 33, [118, 113, 30], ⟨24, true, (344943/1000000)⟩⟩, ⟨.polynomial 34, [117, 114, 16], ⟨34, true, (8127/25000)⟩⟩, ⟨.polynomial 35, [118, 107, 7], ⟨37, true, (140107/500000)⟩⟩, ⟨.polynomial 36, [115, 17, 76], ⟨14, true, (76879/200000)⟩⟩, ⟨.polynomial 37, [116, 17, 72], ⟨49, true, (331061/1000000)⟩⟩, ⟨.polynomial 38, [110, 109, 7], ⟨78, true, (70113/250000)⟩⟩, ⟨.polynomial 39, [110, 109, 10], ⟨89, true, (32121/100000)⟩⟩]
def state4 : List Endpoint := [⟨89, true, (32121/100000)⟩, ⟨78, true, (70113/250000)⟩, ⟨49, true, (331061/1000000)⟩, ⟨14, true, (76879/200000)⟩, ⟨37, true, (140107/500000)⟩, ⟨34, true, (8127/25000)⟩, ⟨24, true, (344943/1000000)⟩, ⟨289, true, (22481/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [53, 30, 80], ⟨127, false, (659227/1000000)⟩⟩, ⟨.polynomial 41, [31, 9, 76], ⟨249, true, (174173/500000)⟩⟩, ⟨.polynomial 42, [105, 104, 26], ⟨125, true, (299943/1000000)⟩⟩, ⟨.polynomial 43, [105, 102, 22], ⟨127, true, (81781/250000)⟩⟩, ⟨.polynomial 44, [106, 102, 27], ⟨129, true, (298813/1000000)⟩⟩, ⟨.polynomial 45, [38, 23, 80], ⟨349, true, (285189/1000000)⟩⟩, ⟨.polynomial 46, [86, 84, 25], ⟨146, true, (81781/250000)⟩⟩, ⟨.polynomial 47, [87, 83, 17], ⟨148, true, (88353/250000)⟩⟩]
def state5 : List Endpoint := [⟨148, true, (88353/250000)⟩, ⟨146, true, (81781/250000)⟩, ⟨349, true, (285189/1000000)⟩, ⟨129, true, (298813/1000000)⟩, ⟨127, true, (81781/250000)⟩, ⟨125, true, (299943/1000000)⟩, ⟨249, true, (174173/500000)⟩, ⟨127, false, (659227/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨148, true, (88353/250000)⟩, ⟨146, true, (81781/250000)⟩, ⟨349, true, (285189/1000000)⟩, ⟨129, true, (298813/1000000)⟩, ⟨127, true, (81781/250000)⟩, ⟨125, true, (299943/1000000)⟩, ⟨249, true, (174173/500000)⟩, ⟨127, false, (659227/1000000)⟩, ⟨89, true, (32121/100000)⟩, ⟨78, true, (70113/250000)⟩, ⟨49, true, (331061/1000000)⟩, ⟨14, true, (76879/200000)⟩, ⟨37, true, (140107/500000)⟩, ⟨34, true, (8127/25000)⟩, ⟨24, true, (344943/1000000)⟩, ⟨289, true, (22481/125000)⟩, ⟨689, true, (13521/100000)⟩, ⟨679, true, (20237/200000)⟩, ⟨157, true, (24657/200000)⟩, ⟨257, true, (26911/200000)⟩, ⟨379, true, (12253/125000)⟩, ⟨17, true, (39679/200000)⟩, ⟨259, true, (12269/125000)⟩, ⟨149, true, (30043/250000)⟩, ⟨359, true, (119499/1000000)⟩, ⟨248, true, (108757/1000000)⟩, ⟨138, true, (51297/500000)⟩, ⟨235, true, (72073/500000)⟩, ⟨246, true, (158943/1000000)⟩, ⟨234, true, (27263/250000)⟩, ⟨157, false, (1593216623713/3137500000000)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨148, false, (374349/500000)⟩, ⟨458, false, (233153525199/500000000000)⟩, ⟨145, false, (34992459947/62500000000)⟩, ⟨349, false, (50509331583/62500000000)⟩, ⟨134, false, (436601/500000)⟩, ⟨345, false, (34974194801/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨128, false, (6482637257/7812500000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (10185464729/15625000000)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨18, false, (374349/500000)⟩, ⟨14, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (1072581290171/1568750000000)⟩, ⟨35, false, (54737/62500)⟩, ⟨34, false, (5208095073/6250000000)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨27, false, (3031500395173/5020000000000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (7411619961/15625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 21, 22, 23, 26, 29, 33, 35, 36, 40, 42, 43, 45, 46, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 77, 78, 80, 81, 82, 83, 84, 86, 88, 90, 91, 92, 95, 96, 97, 98, 99, 100, 102, 104, 106, 107, 109, 110, 111, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 131, 132, 133, 134, 135] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [62, 60, 17], ⟨469, true, (57437/200000)⟩⟩, ⟨.polynomial 49, [12, 49], ⟨15, true, (1001/8000)⟩⟩, ⟨.polynomial 50, [84, 9], ⟨237, true, (9921/100000)⟩⟩, ⟨.polynomial 51, [6, 10], ⟨179, true, (6641/62500)⟩⟩, ⟨.polynomial 52, [76, 34], ⟨137, true, (1109/5000)⟩⟩, ⟨.polynomial 53, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 54, [], ⟨19, false, (249/1000)⟩⟩, ⟨.polynomial 55, [], ⟨12, false, (249/1000)⟩⟩]
def state6 : List Endpoint := [⟨12, false, (249/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨137, true, (1109/5000)⟩, ⟨179, true, (6641/62500)⟩, ⟨237, true, (9921/100000)⟩, ⟨15, true, (1001/8000)⟩, ⟨469, true, (57437/200000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [61, 84, 93, 103, 94, 11, 4], ⟨169, true, (126737/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 0,1, false⟩, [61, 84, 92, 104, 1, 2], ⟨16, false, (103579/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [62, 85, 93, 105, 104, 37, 34], ⟨356, true, (183269/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [63, 86, 94, 106, 23, 8, 31], ⟨367, true, (64419/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 7,8, true⟩, [62, 1, 102, 105, 21, 80, 69], ⟨678, true, (66113/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [62, 1, 98, 106, 11, 85, 31], ⟨156, true, (166767/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [61, 77, 35, 105, 28, 94], ⟨247, true, (32263/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [62, 78, 36, 106, 28, 89], ⟨347, true, (95049/1000000)⟩⟩]
def state7 : List Endpoint := [⟨347, true, (95049/1000000)⟩, ⟨247, true, (32263/250000)⟩, ⟨156, true, (166767/1000000)⟩, ⟨678, true, (66113/500000)⟩, ⟨367, true, (64419/500000)⟩, ⟨356, true, (183269/1000000)⟩, ⟨16, false, (103579/500000)⟩, ⟨169, true, (126737/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [62, 71, 100, 104, 113, 98, 97], ⟨236, true, (14513/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 0,2, true⟩, [61, 86, 95, 0, 11, 9], ⟨26, false, (213477/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [62, 87, 96, 1, 40, 42, 76], ⟨569, true, (19503/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [61, 20, 97, 47, 100, 92, 45], ⟨368, true, (47373/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [62, 83, 24, 5, 42, 84, 78], ⟨579, true, (23387/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [59, 12, 96, 99, 101, 27], ⟨246, true, (170271/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [60, 13, 97, 100, 51, 96, 24], ⟨346, true, (95953/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [61, 14, 98, 101, 65, 46], ⟨146, false, (568289/1000000)⟩⟩]
def state8 : List Endpoint := [⟨146, false, (568289/1000000)⟩, ⟨346, true, (95953/500000)⟩, ⟨246, true, (170271/1000000)⟩, ⟨579, true, (23387/250000)⟩, ⟨368, true, (47373/500000)⟩, ⟨569, true, (19503/200000)⟩, ⟨26, false, (213477/1000000)⟩, ⟨236, true, (14513/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,8, true⟩, [62, 15, 99, 102, 49, 24, 83], ⟨468, true, (44133/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [63, 16, 100, 103, 44, 43, 4], ⟨567, true, (53767/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [63, 92, 97, 10, 9, 4, 105], ⟨267, true, (109681/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [63, 90, 22, 11, 51, 91, 85], ⟨579, true, (47911/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,1, true⟩, [61, 85, 89, 94, 39, 26, 115], ⟨17, true, (103761/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [62, 86, 90, 95, 39, 118, 37], ⟨79, true, (23249/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,1, true⟩, [63, 87, 91, 96, 110, 35, 107], ⟨127, true, (45743/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [64, 88, 92, 97, 37, 53, 46], ⟨279, true, (164343/1000000)⟩⟩]
def state9 : List Endpoint := [⟨279, true, (164343/1000000)⟩, ⟨127, true, (45743/125000)⟩, ⟨79, true, (23249/125000)⟩, ⟨17, true, (103761/500000)⟩, ⟨579, true, (47911/500000)⟩, ⟨267, true, (109681/1000000)⟩, ⟨567, true, (53767/500000)⟩, ⟨468, true, (44133/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨279, true, (164343/1000000)⟩, ⟨127, true, (45743/125000)⟩, ⟨79, true, (23249/125000)⟩, ⟨17, true, (103761/500000)⟩, ⟨579, true, (47911/500000)⟩, ⟨267, true, (109681/1000000)⟩, ⟨567, true, (53767/500000)⟩, ⟨468, true, (44133/250000)⟩, ⟨146, false, (568289/1000000)⟩, ⟨346, true, (95953/500000)⟩, ⟨246, true, (170271/1000000)⟩, ⟨368, true, (47373/500000)⟩, ⟨569, true, (19503/200000)⟩, ⟨26, false, (213477/1000000)⟩, ⟨236, true, (14513/125000)⟩, ⟨156, true, (166767/1000000)⟩, ⟨678, true, (66113/500000)⟩, ⟨356, true, (183269/1000000)⟩, ⟨16, false, (103579/500000)⟩, ⟨169, true, (126737/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨469, true, (57437/200000)⟩, ⟨148, true, (88353/250000)⟩, ⟨146, true, (81781/250000)⟩, ⟨349, true, (285189/1000000)⟩, ⟨689, true, (13521/100000)⟩, ⟨157, true, (24657/200000)⟩, ⟨257, true, (26911/200000)⟩, ⟨149, true, (30043/250000)⟩, ⟨359, true, (119499/1000000)⟩, ⟨234, true, (27263/250000)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨148, false, (374349/500000)⟩, ⟨458, false, (233153525199/500000000000)⟩, ⟨145, false, (34992459947/62500000000)⟩, ⟨349, false, (50509331583/62500000000)⟩, ⟨134, false, (436601/500000)⟩, ⟨345, false, (34974194801/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨128, false, (6482637257/7812500000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨18, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (1072581290171/1568750000000)⟩, ⟨34, false, (5208095073/6250000000)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (7411619961/15625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 18, 19, 21, 22, 23, 24, 25, 31, 32, 33, 34, 48, 50, 51, 55, 56, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 80, 81, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 110, 111, 112, 113, 114, 116, 117, 120, 121, 123, 124, 125, 126, 127, 128, 129] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [34, 54, 58, 63, 9, 17, 11], ⟨367, true, (65889/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [35, 55, 59, 64, 26, 31, 65], ⟨379, true, (27323/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [36, 56, 60, 65, 26, 17, 54], ⟨167, true, (30881/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [37, 57, 61, 66, 25, 15, 29], ⟨679, true, (7143/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, true⟩, [12, 1, 63, 64, 55, 24, 17], ⟨27, false, (539849/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [13, 2, 64, 65, 36, 81, 19], ⟨237, true, (138017/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [14, 3, 65, 66, 80, 16], ⟨247, true, (141437/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [15, 4, 66, 67, 77, 16], ⟨347, true, (10343/100000)⟩⟩]
def state10 : List Endpoint := [⟨347, true, (10343/100000)⟩, ⟨247, true, (141437/1000000)⟩, ⟨237, true, (138017/1000000)⟩, ⟨27, false, (539849/1000000)⟩, ⟨679, true, (7143/50000)⟩, ⟨167, true, (30881/200000)⟩, ⟨379, true, (27323/200000)⟩, ⟨367, true, (65889/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [82, 41], ⟨128, true, (145683/500000)⟩⟩, ⟨.polynomial 57, [32, 52], ⟨248, true, (114279/1000000)⟩⟩, ⟨.polynomial 58, [15, 69], ⟨124, true, (709531/1000000)⟩⟩, ⟨.polynomial 59, [94, 89, 10], ⟨37, true, (158889/500000)⟩⟩, ⟨.polynomial 60, [93, 15, 72], ⟨14, true, (196761/500000)⟩⟩, ⟨.polynomial 61, [95, 90, 20], ⟨48, true, (90633/250000)⟩⟩, ⟨.polynomial 62, [95, 16, 71], ⟨49, true, (46499/125000)⟩⟩, ⟨.polynomial 63, [93, 92, 31], ⟨78, true, (159113/500000)⟩⟩]
def state11 : List Endpoint := [⟨78, true, (159113/500000)⟩, ⟨49, true, (46499/125000)⟩, ⟨48, true, (90633/250000)⟩, ⟨14, true, (196761/500000)⟩, ⟨37, true, (158889/500000)⟩, ⟨124, true, (709531/1000000)⟩, ⟨248, true, (114279/1000000)⟩, ⟨128, true, (145683/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 64, [30, 88, 81], ⟨123, true, (37763/125000)⟩⟩, ⟨.polynomial 65, [10, 45, 80], ⟨245, true, (11531/31250)⟩⟩, ⟨.polynomial 66, [11, 18, 75], ⟨249, true, (19939/50000)⟩⟩, ⟨.polynomial 67, [92, 91, 34], ⟨125, true, (352767/1000000)⟩⟩, ⟨.polynomial 68, [92, 91, 39], ⟨129, true, (312737/1000000)⟩⟩, ⟨.polynomial 69, [13, 88, 84], ⟨345, true, (28943/100000)⟩⟩, ⟨.polynomial 70, [14, 20, 79], ⟨349, true, (66609/200000)⟩⟩, ⟨.polynomial 71, [86, 82, 29], ⟨456, true, (146767/500000)⟩⟩]
def state12 : List Endpoint := [⟨456, true, (146767/500000)⟩, ⟨349, true, (66609/200000)⟩, ⟨345, true, (28943/100000)⟩, ⟨129, true, (312737/1000000)⟩, ⟨125, true, (352767/1000000)⟩, ⟨249, true, (19939/50000)⟩, ⟨245, true, (11531/31250)⟩, ⟨123, true, (37763/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 72, [84, 83, 21], ⟨146, true, (68081/200000)⟩⟩, ⟨.polynomial 73, [84, 82, 21], ⟨469, true, (16443/50000)⟩⟩, ⟨.polynomial 1, [9, 16, 101, 15, 66], ⟨234, true, (121129/1000000)⟩⟩, ⟨.polynomial 2, [16, 98, 8, 99, 66], ⟨246, true, (181047/1000000)⟩⟩, ⟨.polynomial 5, [11, 97, 103, 98, 73], ⟨138, true, (10589/100000)⟩⟩, ⟨.polynomial 7, [2, 52, 18, 98, 66], ⟨248, true, (7787/62500)⟩⟩, ⟨.polynomial 74, [12, 59, 19, 91, 72], ⟨145, true, (127527/1000000)⟩⟩, ⟨.polynomial 9, [20, 90, 3, 91, 39], ⟨247, true, (72871/500000)⟩⟩]
def state13 : List Endpoint := [⟨247, true, (72871/500000)⟩, ⟨145, true, (127527/1000000)⟩, ⟨248, true, (7787/62500)⟩, ⟨138, true, (10589/100000)⟩, ⟨246, true, (181047/1000000)⟩, ⟨234, true, (121129/1000000)⟩, ⟨469, true, (16443/50000)⟩, ⟨146, true, (68081/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 75, [100, 94, 98, 1, 70], ⟨158, true, (30097/125000)⟩⟩, ⟨.polynomial 11, [11, 88, 101, 94, 68], ⟨359, true, (7577/62500)⟩⟩, ⟨.polynomial 12, [23, 89, 13, 3, 75], ⟨149, true, (3979/31250)⟩⟩, ⟨.polynomial 13, [26, 0, 14, 58, 78], ⟨189, true, (8453/50000)⟩⟩, ⟨.polynomial 76, [119, 11, 118, 101, 54], ⟨346, true, (194569/1000000)⟩⟩, ⟨.polynomial 77, [119, 89, 114, 12, 55], ⟨468, true, (194569/1000000)⟩⟩, ⟨.polynomial 14, [19, 93, 17, 99, 70], ⟨259, true, (31289/250000)⟩⟩, ⟨.polynomial 16, [111, 24, 110, 26, 18, 121, 90], ⟨169, true, (145329/1000000)⟩⟩]
def state14 : List Endpoint := [⟨169, true, (145329/1000000)⟩, ⟨259, true, (31289/250000)⟩, ⟨468, true, (194569/1000000)⟩, ⟨346, true, (194569/1000000)⟩, ⟨189, true, (8453/50000)⟩, ⟨149, true, (3979/31250)⟩, ⟨359, true, (7577/62500)⟩, ⟨158, true, (30097/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨169, true, (145329/1000000)⟩, ⟨259, true, (31289/250000)⟩, ⟨468, true, (194569/1000000)⟩, ⟨346, true, (194569/1000000)⟩, ⟨189, true, (8453/50000)⟩, ⟨149, true, (3979/31250)⟩, ⟨359, true, (7577/62500)⟩, ⟨158, true, (30097/125000)⟩, ⟨247, true, (72871/500000)⟩, ⟨248, true, (7787/62500)⟩, ⟨138, true, (10589/100000)⟩, ⟨246, true, (181047/1000000)⟩, ⟨234, true, (121129/1000000)⟩, ⟨469, true, (16443/50000)⟩, ⟨146, true, (68081/200000)⟩, ⟨456, true, (146767/500000)⟩, ⟨349, true, (66609/200000)⟩, ⟨129, true, (312737/1000000)⟩, ⟨125, true, (352767/1000000)⟩, ⟨123, true, (37763/125000)⟩, ⟨78, true, (159113/500000)⟩, ⟨49, true, (46499/125000)⟩, ⟨48, true, (90633/250000)⟩, ⟨14, true, (196761/500000)⟩, ⟨37, true, (158889/500000)⟩, ⟨124, true, (709531/1000000)⟩, ⟨128, true, (145683/500000)⟩, ⟨237, true, (138017/1000000)⟩, ⟨27, false, (539849/1000000)⟩, ⟨379, true, (27323/200000)⟩, ⟨279, true, (164343/1000000)⟩, ⟨127, true, (45743/125000)⟩, ⟨579, true, (47911/500000)⟩, ⟨146, false, (568289/1000000)⟩, ⟨368, true, (47373/500000)⟩, ⟨356, true, (183269/1000000)⟩, ⟨16, false, (103579/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨148, true, (88353/250000)⟩, ⟨157, true, (24657/200000)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨148, false, (374349/500000)⟩, ⟨458, false, (233153525199/500000000000)⟩, ⟨349, false, (50509331583/62500000000)⟩, ⟨134, false, (436601/500000)⟩, ⟨345, false, (34974194801/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨128, false, (6482637257/7812500000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨18, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (1072581290171/1568750000000)⟩, ⟨34, false, (5208095073/6250000000)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨24, false, (69/100)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (7411619961/15625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 23, 24, 25, 26, 27, 28, 29, 31, 34, 35, 38, 40, 41, 44, 48, 51, 57, 58, 60, 61, 63, 67, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 78, [71, 22, 34, 23, 10, 85, 57], ⟨168, true, (97021/1000000)⟩⟩, ⟨.polynomial 79, [62, 22, 61, 85, 33, 23, 56], ⟨789, true, (56509/500000)⟩⟩, ⟨.polynomial 80, [42, 11, 63, 27, 9, 10, 54], ⟨178, true, (27/160)⟩⟩, ⟨.polynomial 81, [88, 20, 16, 92, 24, 80, 54], ⟨69, true, (107951/1000000)⟩⟩, ⟨.polynomial 18, [27, 76, 71, 91, 88, 77, 50], ⟨17, true, (217427/1000000)⟩⟩, ⟨.polynomial 20, [19, 77, 71, 78, 72, 40, 51], ⟨167, true, (6409/40000)⟩⟩, ⟨.polynomial 24, [31, 67, 32, 75, 15, 46, 48], ⟨257, true, (144843/1000000)⟩⟩, ⟨.polynomial 25, [32, 39, 12, 0, 24, 76, 57], ⟨157, true, (66761/500000)⟩⟩]
def state15 : List Endpoint := [⟨157, true, (66761/500000)⟩, ⟨257, true, (144843/1000000)⟩, ⟨167, true, (6409/40000)⟩, ⟨17, true, (217427/1000000)⟩, ⟨69, true, (107951/1000000)⟩, ⟨178, true, (27/160)⟩, ⟨789, true, (56509/500000)⟩, ⟨168, true, (97021/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 28, [47, 84, 34, 21, 17, 8, 59], ⟨689, true, (42027/250000)⟩⟩, ⟨.polynomial 32, [21, 13, 34, 79, 28, 72, 54], ⟨289, true, (97773/500000)⟩⟩, ⟨.polynomial 33, [98, 95, 21], ⟨24, true, (367047/1000000)⟩⟩, ⟨.polynomial 34, [97, 96, 14], ⟨34, true, (380569/1000000)⟩⟩, ⟨.polynomial 82, [97, 48, 45], ⟨14, false, (682447/1000000)⟩⟩, ⟨.polynomial 36, [97, 8, 80], ⟨14, true, (403427/1000000)⟩⟩, ⟨.polynomial 83, [99, 94, 16], ⟨48, true, (380569/1000000)⟩⟩, ⟨.polynomial 39, [95, 11, 6], ⟨89, true, (369059/1000000)⟩⟩]
def state16 : List Endpoint := [⟨89, true, (369059/1000000)⟩, ⟨48, true, (380569/1000000)⟩, ⟨14, true, (403427/1000000)⟩, ⟨14, false, (682447/1000000)⟩, ⟨34, true, (380569/1000000)⟩, ⟨24, true, (367047/1000000)⟩, ⟨289, true, (97773/500000)⟩, ⟨689, true, (42027/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 41, [24, 46, 80], ⟨249, true, (80617/200000)⟩⟩, ⟨.polynomial 44, [94, 93, 17], ⟨129, true, (331329/1000000)⟩⟩, ⟨.polynomial 46, [85, 84, 12], ⟨146, true, (13849/40000)⟩⟩, ⟨.polynomial 47, [86, 84, 16], ⟨148, true, (1419/4000)⟩⟩, ⟨.polynomial 84, [85, 84, 18], ⟨489, true, (149509/500000)⟩⟩, ⟨.polynomial 85, [41, 49], ⟨278, true, (75147/500000)⟩⟩, ⟨.polynomial 49, [8, 77], ⟨15, true, (3283/25000)⟩⟩, ⟨.polynomial 86, [38, 56], ⟨145, true, (16309/125000)⟩⟩]
def state17 : List Endpoint := [⟨145, true, (16309/125000)⟩, ⟨15, true, (3283/25000)⟩, ⟨278, true, (75147/500000)⟩, ⟨489, true, (149509/500000)⟩, ⟨148, true, (1419/4000)⟩, ⟨146, true, (13849/40000)⟩, ⟨129, true, (331329/1000000)⟩, ⟨249, true, (80617/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 87, [0], ⟨134, false, (108691/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [83, 101, 21, 113, 49, 52, 54], ⟨367, true, (167331/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [84, 102, 22, 114, 11, 35, 5], ⟨468, true, (196917/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 7,8, true⟩, [85, 103, 23, 115, 47, 5, 25], ⟨678, true, (38693/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [84, 2, 109, 114, 5, 101, 20], ⟨156, true, (86831/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [16, 96, 24, 113, 88, 66], ⟨27, false, (267937/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [17, 97, 25, 114, 19, 55], ⟨247, true, (146709/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [18, 98, 26, 115, 19, 106], ⟨347, true, (55919/500000)⟩⟩]
def state18 : List Endpoint := [⟨347, true, (55919/500000)⟩, ⟨247, true, (146709/1000000)⟩, ⟨27, false, (267937/500000)⟩, ⟨156, true, (86831/500000)⟩, ⟨678, true, (38693/250000)⟩, ⟨468, true, (196917/1000000)⟩, ⟨367, true, (167331/1000000)⟩, ⟨134, false, (108691/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨347, true, (55919/500000)⟩, ⟨247, true, (146709/1000000)⟩, ⟨27, false, (267937/500000)⟩, ⟨156, true, (86831/500000)⟩, ⟨678, true, (38693/250000)⟩, ⟨468, true, (196917/1000000)⟩, ⟨367, true, (167331/1000000)⟩, ⟨134, false, (108691/125000)⟩, ⟨278, true, (75147/500000)⟩, ⟨148, true, (1419/4000)⟩, ⟨146, true, (13849/40000)⟩, ⟨129, true, (331329/1000000)⟩, ⟨249, true, (80617/200000)⟩, ⟨89, true, (369059/1000000)⟩, ⟨48, true, (380569/1000000)⟩, ⟨14, true, (403427/1000000)⟩, ⟨14, false, (682447/1000000)⟩, ⟨289, true, (97773/500000)⟩, ⟨689, true, (42027/250000)⟩, ⟨157, true, (66761/500000)⟩, ⟨257, true, (144843/1000000)⟩, ⟨17, true, (217427/1000000)⟩, ⟨178, true, (27/160)⟩, ⟨789, true, (56509/500000)⟩, ⟨168, true, (97021/1000000)⟩, ⟨169, true, (145329/1000000)⟩, ⟨259, true, (31289/250000)⟩, ⟨149, true, (3979/31250)⟩, ⟨359, true, (7577/62500)⟩, ⟨248, true, (7787/62500)⟩, ⟨138, true, (10589/100000)⟩, ⟨246, true, (181047/1000000)⟩, ⟨234, true, (121129/1000000)⟩, ⟨469, true, (16443/50000)⟩, ⟨349, true, (66609/200000)⟩, ⟨125, true, (352767/1000000)⟩, ⟨123, true, (37763/125000)⟩, ⟨49, true, (46499/125000)⟩, ⟨124, true, (709531/1000000)⟩, ⟨128, true, (145683/500000)⟩, ⟨127, true, (45743/125000)⟩, ⟨16, false, (103579/500000)⟩, ⟨19, false, (249/1000)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨148, false, (374349/500000)⟩, ⟨458, false, (233153525199/500000000000)⟩, ⟨349, false, (50509331583/62500000000)⟩, ⟨345, false, (34974194801/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨128, false, (6482637257/7812500000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨18, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (1072581290171/1568750000000)⟩, ⟨34, false, (5208095073/6250000000)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨24, false, (69/100)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27507540053/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (7411619961/15625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 27, 29, 30, 31, 32, 33, 37, 38, 41, 42, 43, 44, 45, 48, 50, 51, 53, 57, 58, 63, 68, 70, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [16, 66, 21, 83, 14, 9], ⟨478, true, (20041/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [56, 25, 80, 82, 90, 37, 79], ⟨236, true, (118973/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [54, 12, 78, 33, 80, 75, 32], ⟨368, true, (11959/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [55, 13, 79, 34, 29, 70, 66], ⟨569, true, (105749/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [56, 70, 44, 5, 30, 71, 67], ⟨579, true, (12053/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [53, 30, 80, 81, 43, 17], ⟨246, true, (727/4000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [54, 31, 81, 82, 38, 80, 40], ⟨346, true, (41571/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [55, 32, 82, 83, 59, 34], ⟨146, false, (7089/12500)⟩⟩]
def state19 : List Endpoint := [⟨146, false, (7089/12500)⟩, ⟨346, true, (41571/200000)⟩, ⟨246, true, (727/4000)⟩, ⟨579, true, (12053/125000)⟩, ⟨569, true, (105749/1000000)⟩, ⟨368, true, (11959/125000)⟩, ⟨236, true, (118973/1000000)⟩, ⟨478, true, (20041/200000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [55, 76, 79, 8, 6, 2, 85], ⟨267, true, (56033/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [54, 71, 8, 77, 46, 91, 22], ⟨79, true, (203699/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,1, true⟩, [55, 72, 9, 78, 48, 45, 49], ⟨127, true, (387959/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [56, 73, 10, 79, 23, 37, 28], ⟨279, true, (3041/15625)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [57, 74, 11, 80, 86, 84, 42], ⟨137, true, (122217/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [58, 75, 12, 81, 47, 41, 82], ⟨379, true, (146941/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [59, 76, 13, 82, 24, 17, 38], ⟨167, true, (163191/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [60, 77, 14, 83, 48, 11, 33], ⟨679, true, (81341/500000)⟩⟩]
def state20 : List Endpoint := [⟨679, true, (81341/500000)⟩, ⟨167, true, (163191/1000000)⟩, ⟨379, true, (146941/1000000)⟩, ⟨137, true, (122217/500000)⟩, ⟨279, true, (3041/15625)⟩, ⟨127, true, (387959/1000000)⟩, ⟨79, true, (203699/1000000)⟩, ⟨267, true, (56033/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [8, 1, 81, 82, 48, 52, 14], ⟨237, true, (18703/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [9, 2, 82, 83, 68, 28, 92], ⟨279, false, (511813/1000000)⟩⟩, ⟨.polynomial 56, [56, 62], ⟨128, true, (297887/1000000)⟩⟩, ⟨.polynomial 58, [10, 84], ⟨124, true, (177979/250000)⟩⟩, ⟨.polynomial 0, [105, 104, 13], ⟨34, true, (78771/200000)⟩⟩, ⟨.polynomial 59, [106, 101, 27], ⟨37, true, (353331/1000000)⟩⟩, ⟨.polynomial 61, [106, 101, 27], ⟨48, true, (382917/1000000)⟩⟩, ⟨.polynomial 62, [106, 13, 87], ⟨49, true, (389699/1000000)⟩⟩]
def state21 : List Endpoint := [⟨49, true, (389699/1000000)⟩, ⟨48, true, (382917/1000000)⟩, ⟨37, true, (353331/1000000)⟩, ⟨34, true, (78771/200000)⟩, ⟨124, true, (177979/250000)⟩, ⟨128, true, (297887/1000000)⟩, ⟨279, false, (511813/1000000)⟩, ⟨237, true, (18703/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 63, [104, 103, 28], ⟨78, true, (85193/250000)⟩⟩, ⟨.polynomial 64, [23, 101, 95], ⟨123, true, (304973/1000000)⟩⟩, ⟨.polynomial 65, [27, 46, 94], ⟨245, true, (48069/125000)⟩⟩, ⟨.polynomial 66, [28, 15, 91], ⟨249, true, (434333/1000000)⟩⟩, ⟨.polynomial 67, [105, 104, 31], ⟨125, true, (179831/500000)⟩⟩, ⟨.polynomial 88, [29, 16, 95], ⟨134, true, (56159/125000)⟩⟩, ⟨.polynomial 72, [96, 95, 15], ⟨146, true, (349191/1000000)⟩⟩, ⟨.polynomial 89, [97, 30, 53], ⟨148, true, (72391/200000)⟩⟩]
def state22 : List Endpoint := [⟨148, true, (72391/200000)⟩, ⟨146, true, (349191/1000000)⟩, ⟨134, true, (56159/125000)⟩, ⟨125, true, (179831/500000)⟩, ⟨249, true, (434333/1000000)⟩, ⟨245, true, (48069/125000)⟩, ⟨123, true, (304973/1000000)⟩, ⟨78, true, (85193/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨148, true, (72391/200000)⟩, ⟨146, true, (349191/1000000)⟩, ⟨134, true, (56159/125000)⟩, ⟨125, true, (179831/500000)⟩, ⟨249, true, (434333/1000000)⟩, ⟨245, true, (48069/125000)⟩, ⟨123, true, (304973/1000000)⟩, ⟨78, true, (85193/250000)⟩, ⟨49, true, (389699/1000000)⟩, ⟨48, true, (382917/1000000)⟩, ⟨37, true, (353331/1000000)⟩, ⟨34, true, (78771/200000)⟩, ⟨124, true, (177979/250000)⟩, ⟨128, true, (297887/1000000)⟩, ⟨279, false, (511813/1000000)⟩, ⟨237, true, (18703/125000)⟩, ⟨679, true, (81341/500000)⟩, ⟨379, true, (146941/1000000)⟩, ⟨137, true, (122217/500000)⟩, ⟨279, true, (3041/15625)⟩, ⟨127, true, (387959/1000000)⟩, ⟨146, false, (7089/12500)⟩, ⟨579, true, (12053/125000)⟩, ⟨368, true, (11959/125000)⟩, ⟨478, true, (20041/200000)⟩, ⟨27, false, (267937/500000)⟩, ⟨134, false, (108691/125000)⟩, ⟨278, true, (75147/500000)⟩, ⟨129, true, (331329/1000000)⟩, ⟨14, true, (403427/1000000)⟩, ⟨14, false, (682447/1000000)⟩, ⟨157, true, (66761/500000)⟩, ⟨257, true, (144843/1000000)⟩, ⟨789, true, (56509/500000)⟩, ⟨168, true, (97021/1000000)⟩, ⟨149, true, (3979/31250)⟩, ⟨248, true, (7787/62500)⟩, ⟨16, false, (103579/500000)⟩, ⟨19, false, (249/1000)⟩, ⟨149, false, (29078952967/55000000000)⟩, ⟨148, false, (374349/500000)⟩, ⟨458, false, (233153525199/500000000000)⟩, ⟨349, false, (50509331583/62500000000)⟩, ⟨345, false, (34974194801/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨128, false, (6482637257/7812500000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨18, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (1072581290171/1568750000000)⟩, ⟨34, false, (5208095073/6250000000)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨24, false, (69/100)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (7411619961/15625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 24, 27, 29, 31, 34, 39, 40, 43, 47, 48, 51, 52, 55, 56, 59, 61, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 73, [61, 60, 16], ⟨469, true, (174341/500000)⟩⟩, ⟨.polynomial 90, [25, 61, 34], ⟨489, true, (306223/1000000)⟩⟩, ⟨.polynomial 1, [8, 38, 75, 14, 47], ⟨234, true, (62791/500000)⟩⟩, ⟨.polynomial 2, [15, 73, 7, 74, 47], ⟨246, true, (46811/250000)⟩⟩, ⟨.polynomial 5, [10, 73, 77, 6, 54], ⟨138, true, (21521/200000)⟩⟩, ⟨.polynomial 6, [16, 67, 83, 7, 35], ⟨347, true, (7181/62500)⟩⟩, ⟨.polynomial 91, [84, 6, 15, 68, 36], ⟨478, true, (50753/500000)⟩⟩, ⟨.polynomial 7, [4, 7, 19, 76, 33], ⟨248, true, (64209/500000)⟩⟩]
def state23 : List Endpoint := [⟨248, true, (64209/500000)⟩, ⟨478, true, (50753/500000)⟩, ⟨347, true, (7181/62500)⟩, ⟨138, true, (21521/200000)⟩, ⟨246, true, (46811/250000)⟩, ⟨234, true, (62791/500000)⟩, ⟨489, true, (306223/1000000)⟩, ⟨469, true, (174341/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 74, [13, 43, 20, 71, 55], ⟨145, true, (213/1600)⟩⟩, ⟨.polynomial 9, [21, 70, 5, 71, 30], ⟨247, true, (2949/20000)⟩⟩, ⟨.polynomial 12, [22, 69, 38, 1, 56], ⟨149, true, (66339/500000)⟩⟩, ⟨.polynomial 13, [24, 0, 39, 11, 59], ⟨189, true, (91301/500000)⟩⟩, ⟨.polynomial 77, [91, 46, 86, 13, 49], ⟨468, true, (200319/1000000)⟩⟩, ⟨.polynomial 14, [17, 72, 41, 76, 52], ⟨259, true, (3367/25000)⟩⟩, ⟨.polynomial 16, [85, 22, 84, 43, 42, 93, 70], ⟨169, true, (37889/250000)⟩⟩, ⟨.polynomial 78, [81, 24, 38, 44, 10, 94, 69], ⟨168, true, (50531/500000)⟩⟩]
def state24 : List Endpoint := [⟨168, true, (50531/500000)⟩, ⟨169, true, (37889/250000)⟩, ⟨259, true, (3367/25000)⟩, ⟨468, true, (200319/1000000)⟩, ⟨189, true, (91301/500000)⟩, ⟨149, true, (66339/500000)⟩, ⟨247, true, (2949/20000)⟩, ⟨145, true, (213/1600)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 79, [74, 24, 73, 94, 38, 25, 68], ⟨789, true, (11857/100000)⟩⟩, ⟨.polynomial 81, [96, 45, 16, 100, 25, 88, 65], ⟨69, true, (14241/125000)⟩⟩, ⟨.polynomial 92, [77, 8, 7, 50, 81, 38, 32], ⟨145, true, (26967/200000)⟩⟩, ⟨.polynomial 18, [48, 86, 81, 100, 97, 87, 62], ⟨17, true, (109537/500000)⟩⟩, ⟨.polynomial 24, [32, 78, 33, 84, 12, 51, 60], ⟨257, true, (29667/200000)⟩⟩, ⟨.polynomial 25, [33, 43, 10, 0, 49, 85, 68], ⟨157, true, (8607/62500)⟩⟩, ⟨.polynomial 28, [22, 92, 35, 21, 14, 7, 70], ⟨689, true, (179789/1000000)⟩⟩, ⟨.polynomial 93, [4, 50, 26, 16, 35, 81, 72], ⟨178, true, (178233/1000000)⟩⟩]
def state25 : List Endpoint := [⟨178, true, (178233/1000000)⟩, ⟨689, true, (179789/1000000)⟩, ⟨157, true, (8607/62500)⟩, ⟨257, true, (29667/200000)⟩, ⟨17, true, (109537/500000)⟩, ⟨145, true, (26967/200000)⟩, ⟨69, true, (14241/125000)⟩, ⟨789, true, (11857/100000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 32, [21, 12, 36, 89, 30, 22, 50], ⟨289, true, (209917/1000000)⟩⟩, ⟨.polynomial 33, [107, 104, 21], ⟨24, true, (93311/250000)⟩⟩, ⟨.polynomial 82, [105, 63, 47], ⟨14, false, (340639/500000)⟩⟩, ⟨.polynomial 36, [105, 7, 89], ⟨14, true, (202537/500000)⟩⟩, ⟨.polynomial 83, [107, 102, 15], ⟨48, true, (386319/1000000)⟩⟩, ⟨.polynomial 39, [103, 11, 6], ⟨89, true, (386717/1000000)⟩⟩, ⟨.polynomial 41, [20, 49, 90], ⟨249, true, (217537/500000)⟩⟩, ⟨.polynomial 44, [102, 101, 16], ⟨129, true, (84389/250000)⟩⟩]
def state26 : List Endpoint := [⟨129, true, (84389/250000)⟩, ⟨249, true, (217537/500000)⟩, ⟨89, true, (386717/1000000)⟩, ⟨48, true, (386319/1000000)⟩, ⟨14, true, (202537/500000)⟩, ⟨14, false, (340639/500000)⟩, ⟨24, true, (93311/250000)⟩, ⟨289, true, (209917/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨129, true, (84389/250000)⟩, ⟨249, true, (217537/500000)⟩, ⟨89, true, (386717/1000000)⟩, ⟨48, true, (386319/1000000)⟩, ⟨14, true, (202537/500000)⟩, ⟨14, false, (340639/500000)⟩, ⟨24, true, (93311/250000)⟩, ⟨289, true, (209917/1000000)⟩, ⟨178, true, (178233/1000000)⟩, ⟨689, true, (179789/1000000)⟩, ⟨157, true, (8607/62500)⟩, ⟨257, true, (29667/200000)⟩, ⟨17, true, (109537/500000)⟩, ⟨145, true, (26967/200000)⟩, ⟨69, true, (14241/125000)⟩, ⟨789, true, (11857/100000)⟩, ⟨168, true, (50531/500000)⟩, ⟨169, true, (37889/250000)⟩, ⟨259, true, (3367/25000)⟩, ⟨149, true, (66339/500000)⟩, ⟨248, true, (64209/500000)⟩, ⟨478, true, (50753/500000)⟩, ⟨347, true, (7181/62500)⟩, ⟨138, true, (21521/200000)⟩, ⟨246, true, (46811/250000)⟩, ⟨234, true, (62791/500000)⟩, ⟨469, true, (174341/500000)⟩, ⟨146, true, (349191/1000000)⟩, ⟨125, true, (179831/500000)⟩, ⟨123, true, (304973/1000000)⟩, ⟨78, true, (85193/250000)⟩, ⟨49, true, (389699/1000000)⟩, ⟨37, true, (353331/1000000)⟩, ⟨34, true, (78771/200000)⟩, ⟨124, true, (177979/250000)⟩, ⟨128, true, (297887/1000000)⟩, ⟨237, true, (18703/125000)⟩, ⟨379, true, (146941/1000000)⟩, ⟨137, true, (122217/500000)⟩, ⟨127, true, (387959/1000000)⟩, ⟨27, false, (267937/500000)⟩, ⟨16, false, (103579/500000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (233153525199/500000000000)⟩, ⟨349, false, (50509331583/62500000000)⟩, ⟨345, false, (34974194801/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨128, false, (6482637257/7812500000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨18, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (1072581290171/1568750000000)⟩, ⟨34, false, (5208095073/6250000000)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (7411619961/15625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 24, 25, 26, 27, 28, 29, 31, 33, 35, 38, 39, 40, 42, 43, 44, 45, 47, 49, 50, 52, 57, 69, 70, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 94, [22, 38, 63], ⟨134, true, (45233/100000)⟩⟩, ⟨.polynomial 45, [23, 38, 62], ⟨349, true, (354837/1000000)⟩⟩, ⟨.polynomial 47, [65, 23, 10], ⟨148, true, (372739/1000000)⟩⟩, ⟨.polynomial 84, [24, 64, 18], ⟨489, true, (78269/250000)⟩⟩, ⟨.polynomial 85, [34, 44], ⟨278, true, (81133/500000)⟩⟩, ⟨.polynomial 49, [9, 59], ⟨15, true, (8241/62500)⟩⟩, ⟨.polynomial 87, [19], ⟨134, false, (173033/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [64, 77, 21, 89, 39, 43, 44], ⟨367, true, (7287/40000)⟩⟩]
def state27 : List Endpoint := [⟨367, true, (7287/40000)⟩, ⟨134, false, (173033/200000)⟩, ⟨15, true, (8241/62500)⟩, ⟨278, true, (81133/500000)⟩, ⟨489, true, (78269/250000)⟩, ⟨148, true, (372739/1000000)⟩, ⟨349, true, (354837/1000000)⟩, ⟨134, true, (45233/100000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [65, 78, 22, 90, 11, 28, 4], ⟨468, true, (101393/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [64, 1, 84, 89, 3, 77, 19], ⟨156, true, (87311/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [15, 73, 22, 88, 16, 44], ⟨247, true, (148133/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [16, 74, 23, 89, 44, 10], ⟨347, true, (115511/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [17, 75, 24, 90, 15, 9], ⟨478, true, (103617/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [66, 29, 87, 89, 97, 42, 86], ⟨236, true, (11933/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [64, 41, 85, 38, 87, 83, 37], ⟨368, true, (96131/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [65, 42, 86, 39, 33, 79, 75], ⟨569, true, (109667/1000000)⟩⟩]
def state28 : List Endpoint := [⟨569, true, (109667/1000000)⟩, ⟨368, true, (96131/1000000)⟩, ⟨236, true, (11933/100000)⟩, ⟨478, true, (103617/1000000)⟩, ⟨347, true, (115511/1000000)⟩, ⟨247, true, (148133/1000000)⟩, ⟨156, true, (87311/500000)⟩, ⟨468, true, (101393/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [66, 79, 55, 5, 34, 80, 76], ⟨579, true, (97439/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [63, 34, 87, 88, 51, 18], ⟨246, true, (37473/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [64, 35, 88, 89, 43, 17, 16], ⟨346, true, (216407/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [65, 36, 89, 90, 69, 38], ⟨146, false, (283123/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [64, 81, 57, 8, 6, 2, 90], ⟨267, true, (113187/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,9, true⟩, [64, 80, 8, 86, 52, 98, 23], ⟨79, true, (3293/15625)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,1, true⟩, [65, 81, 9, 87, 56, 50, 57], ⟨127, true, (394187/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [66, 82, 10, 88, 24, 41, 30], ⟨279, true, (41919/200000)⟩⟩]
def state29 : List Endpoint := [⟨279, true, (41919/200000)⟩, ⟨127, true, (394187/1000000)⟩, ⟨79, true, (3293/15625)⟩, ⟨267, true, (113187/1000000)⟩, ⟨146, false, (283123/500000)⟩, ⟨346, true, (216407/1000000)⟩, ⟨246, true, (37473/200000)⟩, ⟨579, true, (97439/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨279, true, (41919/200000)⟩, ⟨127, true, (394187/1000000)⟩, ⟨79, true, (3293/15625)⟩, ⟨267, true, (113187/1000000)⟩, ⟨146, false, (283123/500000)⟩, ⟨346, true, (216407/1000000)⟩, ⟨579, true, (97439/1000000)⟩, ⟨569, true, (109667/1000000)⟩, ⟨368, true, (96131/1000000)⟩, ⟨236, true, (11933/100000)⟩, ⟨478, true, (103617/1000000)⟩, ⟨347, true, (115511/1000000)⟩, ⟨247, true, (148133/1000000)⟩, ⟨156, true, (87311/500000)⟩, ⟨468, true, (101393/500000)⟩, ⟨134, false, (173033/200000)⟩, ⟨278, true, (81133/500000)⟩, ⟨134, true, (45233/100000)⟩, ⟨129, true, (84389/250000)⟩, ⟨14, true, (202537/500000)⟩, ⟨14, false, (340639/500000)⟩, ⟨178, true, (178233/1000000)⟩, ⟨689, true, (179789/1000000)⟩, ⟨257, true, (29667/200000)⟩, ⟨168, true, (50531/500000)⟩, ⟨149, true, (66339/500000)⟩, ⟨248, true, (64209/500000)⟩, ⟨138, true, (21521/200000)⟩, ⟨469, true, (174341/500000)⟩, ⟨146, true, (349191/1000000)⟩, ⟨16, false, (103579/500000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (233153525199/500000000000)⟩, ⟨345, false, (34974194801/62500000000)⟩, ⟨129, false, (56931459649/100000000000)⟩, ⟨128, false, (6482637257/7812500000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨249, false, (54071156947/62500000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨18, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (5208095073/6250000000)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (7411619961/15625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 23, 24, 28, 29, 32, 33, 35, 40, 43, 44, 47, 50, 51, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 102, 103, 104, 105, 106, 107, 108] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [32, 46, 10, 52, 17, 55, 27], ⟨137, true, (250309/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [33, 47, 11, 53, 30, 14, 25], ⟨167, true, (83447/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [34, 48, 12, 54, 30, 9, 24], ⟨679, true, (171321/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [7, 1, 52, 53, 40, 21, 60], ⟨279, false, (102049/200000)⟩⟩, ⟨.polynomial 58, [7, 53], ⟨124, true, (713037/1000000)⟩⟩, ⟨.polynomial 0, [70, 69, 10], ⟨34, true, (402407/1000000)⟩⟩, ⟨.polynomial 61, [70, 67, 20], ⟨48, true, (194393/500000)⟩⟩, ⟨.polynomial 62, [70, 9, 55], ⟨49, true, (24797/62500)⟩⟩]
def state30 : List Endpoint := [⟨49, true, (24797/62500)⟩, ⟨48, true, (194393/500000)⟩, ⟨34, true, (402407/1000000)⟩, ⟨124, true, (713037/1000000)⟩, ⟨279, false, (102049/200000)⟩, ⟨679, true, (171321/1000000)⟩, ⟨167, true, (83447/500000)⟩, ⟨137, true, (250309/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 64, [17, 66, 61], ⟨123, true, (30533/100000)⟩⟩, ⟨.polynomial 65, [21, 32, 61], ⟨245, true, (97367/250000)⟩⟩, ⟨.polynomial 66, [22, 10, 58], ⟨249, true, (56341/125000)⟩⟩, ⟨.polynomial 67, [70, 69, 24], ⟨125, true, (180311/500000)⟩⟩, ⟨.polynomial 88, [23, 11, 62], ⟨134, true, (22941/50000)⟩⟩, ⟨.polynomial 72, [63, 62, 11], ⟨146, true, (176447/500000)⟩⟩, ⟨.polynomial 89, [64, 24, 35], ⟨148, true, (7497/20000)⟩⟩, ⟨.polynomial 73, [64, 63, 12], ⟨469, true, (357321/1000000)⟩⟩]
def state31 : List Endpoint := [⟨469, true, (357321/1000000)⟩, ⟨148, true, (7497/20000)⟩, ⟨146, true, (176447/500000)⟩, ⟨134, true, (22941/50000)⟩, ⟨125, true, (180311/500000)⟩, ⟨249, true, (56341/125000)⟩, ⟨245, true, (97367/250000)⟩, ⟨123, true, (30533/100000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 1, [7, 42, 76, 11, 51], ⟨234, true, (127169/1000000)⟩⟩, ⟨.polynomial 2, [12, 74, 6, 75, 51], ⟨246, true, (95053/500000)⟩⟩, ⟨.polynomial 5, [9, 74, 78, 5, 58], ⟨138, true, (54509/500000)⟩⟩, ⟨.polynomial 6, [13, 69, 82, 6, 39], ⟨347, true, (29391/250000)⟩⟩, ⟨.polynomial 91, [83, 5, 13, 70, 40], ⟨478, true, (52121/500000)⟩⟩, ⟨.polynomial 7, [4, 6, 16, 77, 36], ⟨248, true, (26349/200000)⟩⟩, ⟨.polynomial 74, [12, 47, 17, 73, 59], ⟨145, true, (68189/500000)⟩⟩, ⟨.polynomial 9, [18, 72, 5, 73, 27], ⟨247, true, (148331/1000000)⟩⟩]
def state32 : List Endpoint := [⟨247, true, (148331/1000000)⟩, ⟨145, true, (68189/500000)⟩, ⟨248, true, (26349/200000)⟩, ⟨478, true, (52121/500000)⟩, ⟨347, true, (29391/250000)⟩, ⟨138, true, (54509/500000)⟩, ⟨246, true, (95053/500000)⟩, ⟨234, true, (127169/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨247, true, (148331/1000000)⟩, ⟨145, true, (68189/500000)⟩, ⟨248, true, (26349/200000)⟩, ⟨478, true, (52121/500000)⟩, ⟨347, true, (29391/250000)⟩, ⟨138, true, (54509/500000)⟩, ⟨246, true, (95053/500000)⟩, ⟨469, true, (357321/1000000)⟩, ⟨146, true, (176447/500000)⟩, ⟨125, true, (180311/500000)⟩, ⟨123, true, (30533/100000)⟩, ⟨49, true, (24797/62500)⟩, ⟨48, true, (194393/500000)⟩, ⟨34, true, (402407/1000000)⟩, ⟨124, true, (713037/1000000)⟩, ⟨279, false, (102049/200000)⟩, ⟨137, true, (250309/1000000)⟩, ⟨127, true, (394187/1000000)⟩, ⟨146, false, (283123/500000)⟩, ⟨579, true, (97439/1000000)⟩, ⟨368, true, (96131/1000000)⟩, ⟨278, true, (81133/500000)⟩, ⟨129, true, (84389/250000)⟩, ⟨14, true, (202537/500000)⟩, ⟨257, true, (29667/200000)⟩, ⟨168, true, (50531/500000)⟩, ⟨16, false, (103579/500000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (233153525199/500000000000)⟩, ⟨345, false, (34974194801/62500000000)⟩, ⟨125, false, (415729363837/500000000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨18, false, (374349/500000)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (5208095073/6250000000)⟩, ⟨29, false, (152194419871/275000000000)⟩, ⟨589, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (7411619961/15625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 17, 18, 19, 20, 23, 25, 28, 30, 32, 40, 42, 43, 47, 48, 54, 55, 56, 57, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 90, 91, 92, 93] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 12, [14, 40, 22, 1, 30], ⟨149, true, (135121/1000000)⟩⟩, ⟨.polynomial 77, [56, 26, 53, 9, 27], ⟨468, true, (40759/200000)⟩⟩, ⟨.polynomial 78, [47, 14, 22, 25, 7, 57, 38], ⟨168, true, (102287/1000000)⟩⟩, ⟨.polynomial 79, [42, 14, 41, 57, 22, 15, 38], ⟨789, true, (7557/62500)⟩⟩, ⟨.polynomial 81, [59, 26, 11, 62, 15, 54, 35], ⟨69, true, (116263/1000000)⟩⟩, ⟨.polynomial 92, [45, 5, 4, 29, 48, 22, 20], ⟨145, true, (138163/1000000)⟩⟩, ⟨.polynomial 18, [29, 52, 48, 62, 60, 53, 35], ⟨17, true, (219347/1000000)⟩⟩, ⟨.polynomial 93, [1, 28, 16, 10, 21, 46, 39], ⟨178, true, (183077/1000000)⟩⟩]
def state33 : List Endpoint := [⟨178, true, (183077/1000000)⟩, ⟨17, true, (219347/1000000)⟩, ⟨145, true, (138163/1000000)⟩, ⟨69, true, (116263/1000000)⟩, ⟨789, true, (7557/62500)⟩, ⟨168, true, (102287/1000000)⟩, ⟨468, true, (40759/200000)⟩, ⟨149, true, (135121/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 82, [63, 34, 26], ⟨14, false, (170101/250000)⟩⟩, ⟨.polynomial 36, [63, 2, 51], ⟨14, true, (405347/1000000)⟩⟩, ⟨.polynomial 83, [65, 62, 8], ⟨48, true, (77959/200000)⟩⟩, ⟨.polynomial 94, [15, 27, 53], ⟨134, true, (460873/1000000)⟩⟩, ⟨.polynomial 47, [54, 15, 4], ⟨148, true, (380319/1000000)⟩⟩, ⟨.polynomial 84, [16, 54, 9], ⟨489, true, (159077/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [51, 63, 9, 71, 3, 16, 0], ⟨468, true, (6451/31250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [6, 57, 8, 69, 28, 3], ⟨347, true, (29499/250000)⟩⟩]
def state34 : List Endpoint := [⟨347, true, (29499/250000)⟩, ⟨468, true, (6451/31250)⟩, ⟨489, true, (159077/500000)⟩, ⟨148, true, (380319/1000000)⟩, ⟨134, true, (460873/1000000)⟩, ⟨48, true, (77959/200000)⟩, ⟨14, true, (405347/1000000)⟩, ⟨14, false, (170101/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨347, true, (29499/250000)⟩, ⟨468, true, (6451/31250)⟩, ⟨148, true, (380319/1000000)⟩, ⟨134, true, (460873/1000000)⟩, ⟨48, true, (77959/200000)⟩, ⟨14, true, (405347/1000000)⟩, ⟨14, false, (170101/250000)⟩, ⟨17, true, (219347/1000000)⟩, ⟨168, true, (102287/1000000)⟩, ⟨138, true, (54509/500000)⟩, ⟨246, true, (95053/500000)⟩, ⟨146, true, (176447/500000)⟩, ⟨123, true, (30533/100000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (233153525199/500000000000)⟩, ⟨124, false, (436601/500000)⟩, ⟨234, false, (10185464729/15625000000)⟩, ⟨18, false, (374349/500000)⟩, ⟨34, false, (5208095073/6250000000)⟩, ⟨578, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (27525805199/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 3, 4, 5, 6, 7, 9, 13, 21, 22, 24, 26, 43, 44, 47, 49, 50, 52, 55, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 75] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [6, 20, 7, 31, 4, 2], ⟨478, true, (105261/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [18, 9, 30, 31, 34, 13, 29], ⟨236, true, (59687/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [17, 13, 29, 12, 30, 27, 11], ⟨368, true, (96487/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [17, 22, 2, 24, 6, 27, 12], ⟨137, true, (126999/500000)⟩⟩, ⟨.polynomial 61, [36, 33, 5], ⟨48, true, (24527/62500)⟩⟩, ⟨.polynomial 64, [3, 32, 27], ⟨123, true, (152687/500000)⟩⟩, ⟨.polynomial 88, [6, 2, 26], ⟨134, true, (232497/500000)⟩⟩, ⟨.polynomial 5, [1, 32, 35, 0, 23], ⟨138, true, (21981/200000)⟩⟩]
def state35 : List Endpoint := [⟨138, true, (21981/200000)⟩, ⟨134, true, (232497/500000)⟩, ⟨123, true, (152687/500000)⟩, ⟨48, true, (24527/62500)⟩, ⟨137, true, (126999/500000)⟩, ⟨368, true, (96487/1000000)⟩, ⟨236, true, (59687/500000)⟩, ⟨478, true, (105261/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 78, [30, 3, 5, 13, 0, 40, 26], ⟨168, true, (51499/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [26, 0, 38, 39, 42, 3, 37], ⟨236, true, (5969/50000)⟩⟩, ⟨.polynomial 64, [0, 37, 32], ⟨123, true, (15269/50000)⟩⟩]
def state36 : List Endpoint := [⟨123, true, (15269/50000)⟩, ⟨236, true, (5969/50000)⟩, ⟨168, true, (51499/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def factor0 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[3]), (-1,[0]), ((-21/250),[])]
def factor2 : Polynomial := [(1,[4]), (-1,[1]), ((-21/250),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor4 : Polynomial := [(1,[9]), (-1,[7]), ((-93/458),[])]
def factor5 : Polynomial := [(-1,[6]), (1,[1])]
def factor6 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation7
def terms : SignedPoly := [((-2697/5000),[]), (1,[(0,8,4)]), (1,[(0,4,1)]), (1,[(8,6,7)]), (-1,[(1,6,7)])]
end CoordinateRelation7
def factor7 : Polynomial := [(-1,[11]), (1,[3, 10]), (-1,[0, 10]), (1,[5]), (1,[8, 11]), (-1,[6, 11]), (-1,[9, 10]), (1,[7, 10]), (1,[5, 6]), (-1,[5, 8]), ((-2697/5000),[])]
namespace CoordinateRelation8
def rel : Relation := Relation.quad (3,8,4,5) [7] true
end CoordinateRelation8
def factor8 : Polynomial := [(1,[2, 11]), (-1,[2]), (-1,[3, 4]), (-1,[11]), ((551/1000),[]), (1,[3, 10])]
def factor9 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[5, 12]), (1,[0, 12]), ((249/1000),[])]
def factor12 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-15269/50000),[])]
def factor13 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((907/1000),[]), (1,[3, 8])]
def factor20 : Polynomial := [(1,[0]), ((-15563/125000),[])]
def factor21 : Polynomial := [(1,[6]), ((-8079/62500),[])]
def factor22 : Polynomial := [(-1,[8]), ((220/251),[])]
def factor23 : Polynomial := [(1,[10]), ((-705677/1000000),[])]
def factor24 : Polynomial := [(-1,[12]), ((31657/55000),[])]
def factor25 : Polynomial := [(1,[2]), ((-53263/100000),[])]
def factor26 : Polynomial := [(-1,[5]), ((436601/500000),[])]
def factor27 : Polynomial := [(-1,[2]), ((54737/62500),[])]
def factor28 : Polynomial := [(1,[11]), ((-15563/125000),[])]
def factor29 : Polynomial := [(-1,[3]), ((436601/500000),[])]
def factor30 : Polynomial := [(-1,[4]), ((54737/62500),[])]
def factor31 : Polynomial := [(1,[4]), ((-213511/500000),[])]
def factor32 : Polynomial := [(1,[9]), ((-5257/12500),[])]
def factor33 : Polynomial := [(-1,[9]), ((390121/500000),[])]
def factor34 : Polynomial := [(1,[12]), ((-71183/500000),[])]
def factor35 : Polynomial := [(1,[7]), ((-6797/31250),[])]
def factor36 : Polynomial := [(-1,[10]), (1,[])]
def factor37 : Polynomial := [(1,[8]), ((-175471/500000),[])]
def factor38 : Polynomial := [(1,[3]), ((-53403/125000),[])]
def factor39 : Polynomial := [(1,[5]), ((-106211/200000),[])]
def factor40 : Polynomial := [(-1,[13]), (1,[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36, .physical 37, .physical 38, .physical 39, .physical 40], [(54,[20, 21]), (72,[20, 22]), (26,[20, 23]), (3,[20, 24]), (48,[25, 26]), (40,[27, 28]), (6,[29, 30]), (66,[29, 23]), (55,[30, 26]), (46,[31, 32]), (36,[30, 33]), (81,[30, 28]), (100,[26, 22]), (51,[26, 34]), (48,[21, 28]), (48,[35, 36]), (44,[35, 24]), (33,[37, 28]), (33,[32, 36]), (55,[0]), (22,[1, 36]), (54,[2, 38]), (12,[3, 26]), (22,[4, 27]), (54,[5, 38]), (82,[5, 39]), (44,[5, 40]), (59,[6]), (48,[7]), (40,[8]), (54,[9]), (72,[10]), (3,[11]), (38,[12]), (44,[13]), (44,[14]), (22,[15]), (22,[16]), (52,[17]), (81,[18]), (20,[19])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors BoundsRppmmm.Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state36, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := BoundsRppmmm.Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := p.projected_budgets.2.t7
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_bounds.overlap_rational.1
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.projected_bounds.overlap_rational.2.2.1
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).2
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.order
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation7.terms (by
      have hSpread := p.quad_spread (i := 0) (j := 3) (k := 4) (l := 7) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 0) (b := 8)
          (c := 4) (d := 1) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 0) (b := 8) (c := 4) (d := 1) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 0) (b := 8) (c := 4) (d := 1) (r := 7) hs (by decide +kernel))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (8,1,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (8,1,7)) (sg := false) hs (by decide +kernel)))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (0,4,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (0,4,7)) (sg := true) hs (by decide +kernel)))
      have hS := hSpread.1
      have hg := le_abs_self (sarea (W 1) (W 6) (W 7)-sarea (W 8) (W 6) (W 7))
      norm_num [CoordinateRelation7.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation7.terms) hs (by decide +kernel) hr
    unfold factor7
    norm_num [CoordinateRelation7.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [7] true (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation8.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation8.rel.index facts true).getD [] = (CoordinateRelation8.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation8.rel.terms) hs (by decide +kernel) hr
    unfold factor8
    norm_num [CoordinateRelation8.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, false, (249/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,1,9)) ≤ (((249/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (15269/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((15269/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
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
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨578, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 0).1
    have h' : (15563/125000) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,BoundsRppmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (8079/62500) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,BoundsRppmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (220/251) := by
      norm_num [Box.upper,BoundsRppmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).1
    have h' : (705677/1000000) ≤ coords a h b c e f X 10 := by
      norm_num [Box.lower,BoundsRppmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).2
    have h' : coords a h b c e f X 12 ≤ (31657/55000) := by
      norm_num [Box.upper,BoundsRppmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).1
    have h' : (53263/100000) ≤ coords a h b c e f X 2 := by
      norm_num [Box.lower,BoundsRppmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (436601/500000) := by
      norm_num [Box.upper,BoundsRppmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (54737/62500) := by
      norm_num [Box.upper,BoundsRppmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (15563/125000) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,BoundsRppmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (436601/500000) := by
      norm_num [Box.upper,BoundsRppmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (54737/62500) := by
      norm_num [Box.upper,BoundsRppmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (213511/500000) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,BoundsRppmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (5257/12500) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,BoundsRppmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (390121/500000) := by
      norm_num [Box.upper,BoundsRppmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (71183/500000) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,BoundsRppmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (6797/31250) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,BoundsRppmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,BoundsRppmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).1
    have h' : (175471/500000) ≤ coords a h b c e f X 8 := by
      norm_num [Box.lower,BoundsRppmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (53403/125000) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,BoundsRppmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).1
    have h' : (106211/200000) ≤ coords a h b c e f X 5 := by
      norm_num [Box.lower,BoundsRppmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,BoundsRppmmm.Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hFQR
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
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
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
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  exact weighted_false p hbox hs hstate36


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRppmmm.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rppmmmmm
