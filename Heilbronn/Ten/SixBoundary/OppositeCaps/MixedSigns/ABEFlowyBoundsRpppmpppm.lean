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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFlowyBoundsRpppmp

/-! The scalar contradiction of the AB/EF route BoundsRpppmpppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.BoundsRpppmpppm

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

def facts : List SFact := [Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (7,2,8) true, Bracket.fact (7,2,9) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,8) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-5121895541/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((2928633199/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((2628035963/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-40770687471/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((18098141819/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (3,5,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-7850639407/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (4,1,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-6137558677/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((92497012627/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb16 := (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,8) true) :: (Bracket.fact (1,6,8) true) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .hull 5, .central true, .hull 4, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨3, .hull 6, .central true, .hull 4, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht16 (by rfl)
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
  have hf19 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb20 := (Bracket.fact (2,5,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 5) (V 1) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (4,5,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (2,5,6) true
    change 0 < sarea (W 2) (W 5) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (2,5,6) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨158, false, (196235072879/250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨356, false, (40649/62500)⟩, ⟨135, false, (216853/250000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (92923/125000)⟩, ⟨123, false, (81298053931/125000000000)⟩, ⟨235, false, (92923/125000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (820319853019/1000000000000)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨13, false, (81297539141/125000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (46689811811/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨156, true, (70249767507/500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25743655491/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109840076979/250000000000)⟩, ⟨345, true, (33147/250000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRpppmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (196235072879/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((196235072879/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,6) true (40649/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((40649/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (216853/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((216853/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (87092292907/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((87092292907/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (2303877225731/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2303877225731/2750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (92923/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((92923/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (218993/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((218993/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (43698432521/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((43698432521/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (92923/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((92923/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (81298053931/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((81298053931/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (92923/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((92923/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (855106918081/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((855106918081/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (81297539141/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((81297539141/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (374897/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((374897/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (820319853019/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((820319853019/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (1556187448169/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((1556187448169/2750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (81297539141/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((81297539141/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (216853/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((216853/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (40951167323/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((40951167323/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (2984155427019/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((2984155427019/5500000000000))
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
    cap_seed hs (0,2,3) true (46689811811/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((46689811811/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (70249767507/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-70249767507/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (25743655491/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-25743655491/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (97799962461/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-97799962461/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109840076979/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109840076979/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (33147/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-33147/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(-1,[245, 269]), (1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,3,4,1⟩
def clause : Clause := [[(-1,[38, 148]), (1,[48, 138]), (-1,[18, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 3 2 4 1 8
def clause : Clause := [[(-1,[124, 38]), (-1,[148, 23]), (1,[128, 34]), (-1,[248, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 3 4 1 8
def clause : Clause := [[(1,[134, 58]), (-1,[148, 35]), (-1,[138, 45]), (-1,[348, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 1 2 4 7 9
def clause : Clause := [[(-1,[247, 19]), (-1,[479, 12]), (-1,[279, 14]), (1,[249, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 7 2 4 1 8
def clause : Clause := [[(1,[124, 78]), (-1,[148, 27]), (-1,[128, 47]), (-1,[248, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 8 2 4 1 9
def clause : Clause := [[(1,[124, 89]), (-1,[149, 28]), (-1,[129, 48]), (-1,[249, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(-1,[256, 89]), (1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 8 2 1 6 7
def clause : Clause := [[(-1,[126, 78]), (1,[167, 28]), (-1,[267, 18]), (-1,[127, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 8 2 6 7 9
def clause : Clause := [[(-1,[267, 89]), (1,[679, 28]), (-1,[279, 68]), (-1,[269, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 5 1 0 3 6 8
def clause : Clause := [[(-1,[36, 158]), (-1,[368, 15]), (-1,[68, 135]), (1,[38, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 7 0 3 5 8
def clause : Clause := [[(-1,[35, 178]), (-1,[358, 17]), (1,[58, 137]), (-1,[38, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 0 3 2 5 6 8
def clause : Clause := [[(-1,[256, 38]), (-1,[568, 23]), (1,[268, 35]), (-1,[258, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨3,0,2,5,7⟩
def clause : Clause := [[(-1,[23, 357]), (1,[35, 237]), (-1,[37, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(1,[134, 78]), (-1,[148, 37]), (-1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C47.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C48.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C49.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 9) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [62, 58, 33], ⟨125, true, (326499/1000000)⟩⟩, ⟨.polynomial 1, [84, 73, 83, 75, 18], ⟨15, true, (110309/1000000)⟩⟩, ⟨.polynomial 2, [85, 73, 83, 77, 20], ⟨56, true, (79953/500000)⟩⟩, ⟨.polynomial 3, [72, 67, 70, 68, 8], ⟨234, true, (108011/1000000)⟩⟩, ⟨.polynomial 4, [70, 58, 67, 66, 10], ⟨246, true, (4869/40000)⟩⟩, ⟨.polynomial 5, [88, 55, 84, 57, 26], ⟨358, true, (123969/1000000)⟩⟩, ⟨.polynomial 6, [88, 0, 85, 55, 26], ⟨138, true, (197159/1000000)⟩⟩, ⟨.polynomial 7, [96, 45, 83, 72, 22], ⟨247, true, (24137/200000)⟩⟩]
def state0 : List Endpoint := [⟨247, true, (24137/200000)⟩, ⟨138, true, (197159/1000000)⟩, ⟨358, true, (123969/1000000)⟩, ⟨246, true, (4869/40000)⟩, ⟨234, true, (108011/1000000)⟩, ⟨56, true, (79953/500000)⟩, ⟨15, true, (110309/1000000)⟩, ⟨125, true, (326499/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [4, 45, 73, 58, 12], ⟨248, true, (27177/250000)⟩⟩, ⟨.polynomial 9, [92, 40, 7, 55, 12], ⟨59, true, (1717/15625)⟩⟩, ⟨.polynomial 10, [93, 40, 7, 57, 12], ⟨57, true, (61051/500000)⟩⟩, ⟨.polynomial 11, [10, 58, 72, 60, 23], ⟨157, true, (102021/1000000)⟩⟩, ⟨.polynomial 12, [99, 48, 84, 77, 27], ⟨129, true, (48807/500000)⟩⟩, ⟨.polynomial 13, [95, 50, 90, 6, 17], ⟨18, true, (152537/1000000)⟩⟩, ⟨.polynomial 14, [96, 45, 86, 63, 28], ⟨139, true, (54909/500000)⟩⟩, ⟨.polynomial 15, [94, 52, 1, 65, 16], ⟨48, true, (33343/250000)⟩⟩]
def state1 : List Endpoint := [⟨48, true, (33343/250000)⟩, ⟨139, true, (54909/500000)⟩, ⟨18, true, (152537/1000000)⟩, ⟨129, true, (48807/500000)⟩, ⟨157, true, (102021/1000000)⟩, ⟨57, true, (61051/500000)⟩, ⟨59, true, (1717/15625)⟩, ⟨248, true, (27177/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [79, 47, 3, 55, 22], ⟨149, true, (99033/1000000)⟩⟩, ⟨.polynomial 17, [82, 96, 54, 107, 8, 99, 38], ⟨128, true, (152561/500000)⟩⟩, ⟨.polynomial 17, [83, 97, 55, 108, 9, 100, 23], ⟨34, true, (298293/1000000)⟩⟩, ⟨.polynomial 18, [89, 95, 66, 108, 80, 0, 35], ⟨237, true, (115413/1000000)⟩⟩, ⟨.polynomial 19, [57, 103, 13, 98, 70, 18, 24], ⟨58, true, (297261/1000000)⟩⟩, ⟨.polynomial 20, [13, 93, 55, 108, 74, 98, 28], ⟨17, true, (27887/250000)⟩⟩, ⟨.polynomial 21, [87, 93, 59, 108, 13, 95, 27], ⟨46, true, (60039/500000)⟩⟩, ⟨.polynomial 22, [60, 108, 5, 99, 14, 1, 31], ⟨78, true, (135409/1000000)⟩⟩]
def state2 : List Endpoint := [⟨78, true, (135409/1000000)⟩, ⟨46, true, (60039/500000)⟩, ⟨17, true, (27887/250000)⟩, ⟨58, true, (297261/1000000)⟩, ⟨237, true, (115413/1000000)⟩, ⟨34, true, (298293/1000000)⟩, ⟨128, true, (152561/500000)⟩, ⟨149, true, (99033/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [7, 108, 11, 8, 87, 10, 32], ⟨89, true, (167637/1000000)⟩⟩, ⟨.polynomial 24, [87, 0, 79, 4, 84, 96, 47], ⟨569, true, (31877/250000)⟩⟩, ⟨.polynomial 25, [84, 2, 82, 12, 83, 97, 48], ⟨167, true, (97177/1000000)⟩⟩, ⟨.polynomial 26, [83, 2, 80, 98, 81, 3, 49], ⟨679, true, (19953/200000)⟩⟩, ⟨.polynomial 27, [73, 91, 55, 24, 13, 23, 36], ⟨369, true, (50319/500000)⟩⟩, ⟨.polynomial 28, [110, 89, 100, 99, 108, 91, 52], ⟨368, true, (112813/1000000)⟩⟩, ⟨.polynomial 29, [107, 91, 68, 118, 106, 29, 39], ⟨17, true, (23843/200000)⟩⟩, ⟨.polynomial 30, [114, 66, 25, 107, 110, 72, 44], ⟨347, true, (14913/125000)⟩⟩]
def state3 : List Endpoint := [⟨347, true, (14913/125000)⟩, ⟨17, true, (23843/200000)⟩, ⟨368, true, (112813/1000000)⟩, ⟨369, true, (50319/500000)⟩, ⟨679, true, (19953/200000)⟩, ⟨167, true, (97177/1000000)⟩, ⟨569, true, (31877/250000)⟩, ⟨89, true, (167637/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [113, 64, 2, 30, 103, 81, 50], ⟨156, true, (74103/500000)⟩⟩, ⟨.polynomial 32, [116, 59, 27, 2, 112, 21, 46], ⟨137, true, (3939/31250)⟩⟩, ⟨.polynomial 33, [83, 105, 32, 4, 116, 63, 54], ⟨168, true, (78257/500000)⟩⟩, ⟨.polynomial 34, [121, 12, 30], ⟨24, true, (334803/1000000)⟩⟩, ⟨.polynomial 35, [117, 107, 6], ⟨38, true, (298813/1000000)⟩⟩, ⟨.polynomial 36, [113, 6, 75], ⟨14, true, (61043/200000)⟩⟩, ⟨.polynomial 37, [27, 14, 66], ⟨58, true, (350511/1000000)⟩⟩, ⟨.polynomial 38, [19, 100, 86], ⟨235, true, (301413/1000000)⟩⟩]
def state4 : List Endpoint := [⟨235, true, (301413/1000000)⟩, ⟨58, true, (350511/1000000)⟩, ⟨14, true, (61043/200000)⟩, ⟨38, true, (298813/1000000)⟩, ⟨24, true, (334803/1000000)⟩, ⟨168, true, (78257/500000)⟩, ⟨137, true, (3939/31250)⟩, ⟨156, true, (74103/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨235, true, (301413/1000000)⟩, ⟨58, true, (350511/1000000)⟩, ⟨14, true, (61043/200000)⟩, ⟨38, true, (298813/1000000)⟩, ⟨24, true, (334803/1000000)⟩, ⟨168, true, (78257/500000)⟩, ⟨137, true, (3939/31250)⟩, ⟨156, true, (74103/500000)⟩, ⟨347, true, (14913/125000)⟩, ⟨17, true, (23843/200000)⟩, ⟨369, true, (50319/500000)⟩, ⟨679, true, (19953/200000)⟩, ⟨167, true, (97177/1000000)⟩, ⟨569, true, (31877/250000)⟩, ⟨78, true, (135409/1000000)⟩, ⟨46, true, (60039/500000)⟩, ⟨149, true, (99033/1000000)⟩, ⟨48, true, (33343/250000)⟩, ⟨139, true, (54909/500000)⟩, ⟨129, true, (48807/500000)⟩, ⟨157, true, (102021/1000000)⟩, ⟨57, true, (61051/500000)⟩, ⟨59, true, (1717/15625)⟩, ⟨248, true, (27177/250000)⟩, ⟨247, true, (24137/200000)⟩, ⟨138, true, (197159/1000000)⟩, ⟨358, true, (123969/1000000)⟩, ⟨246, true, (4869/40000)⟩, ⟨234, true, (108011/1000000)⟩, ⟨15, true, (110309/1000000)⟩, ⟨158, false, (196235072879/250000000000)⟩, ⟨135, false, (216853/250000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨239, false, (92923/125000)⟩, ⟨123, false, (81298053931/125000000000)⟩, ⟨235, false, (92923/125000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (820319853019/1000000000000)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨13, false, (81297539141/125000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (46689811811/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25743655491/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109840076979/250000000000)⟩, ⟨345, true, (33147/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 40, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 74, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 94, 95, 96, 98, 101, 102, 103, 105, 107, 108, 109, 111, 112, 113, 116, 120, 121, 122, 123, 124, 126, 127, 130] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [24, 78, 63], ⟨245, true, (61337/200000)⟩⟩, ⟨.polynomial 40, [80, 78, 8], ⟨125, true, (167103/500000)⟩⟩, ⟨.polynomial 41, [81, 76, 15], ⟨259, true, (78377/250000)⟩⟩, ⟨.polynomial 42, [80, 79, 15], ⟨127, true, (283177/1000000)⟩⟩, ⟨.polynomial 43, [81, 79, 9], ⟨128, true, (171257/500000)⟩⟩, ⟨.polynomial 44, [81, 79, 16], ⟨279, true, (57153/200000)⟩⟩, ⟨.polynomial 45, [26, 60, 59], ⟨158, true, (288021/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [58, 34, 22, 101, 10, 89, 78], ⟨368, true, (32327/250000)⟩⟩]
def state5 : List Endpoint := [⟨368, true, (32327/250000)⟩, ⟨158, true, (288021/1000000)⟩, ⟨279, true, (57153/200000)⟩, ⟨128, true, (171257/500000)⟩, ⟨127, true, (283177/1000000)⟩, ⟨259, true, (78377/250000)⟩, ⟨125, true, (167103/500000)⟩, ⟨245, true, (61337/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [57, 83, 93, 102, 10, 89, 67], ⟨146, true, (177313/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [58, 84, 94, 103, 18, 5, 62], ⟨167, true, (13009/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [57, 78, 31, 99, 27, 81, 72], ⟨478, true, (6083/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [57, 78, 98, 101, 28, 82, 70], ⟨468, true, (125369/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [57, 4, 97, 102, 104, 13], ⟨56, true, (171659/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [58, 5, 98, 103, 60, 39], ⟨356, false, (561931/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [59, 6, 99, 104, 102, 22, 3], ⟨467, true, (49017/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [60, 7, 100, 105, 44, 85, 8], ⟨156, true, (807/4000)⟩⟩]
def state6 : List Endpoint := [⟨156, true, (807/4000)⟩, ⟨467, true, (49017/500000)⟩, ⟨356, false, (561931/1000000)⟩, ⟨56, true, (171659/1000000)⟩, ⟨468, true, (125369/1000000)⟩, ⟨478, true, (6083/62500)⟩, ⟨167, true, (13009/100000)⟩, ⟨146, true, (177313/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [59, 79, 37, 104, 101, 4, 71], ⟨678, true, (123797/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [59, 77, 26, 105, 21, 98], ⟨247, true, (63803/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [60, 78, 27, 106, 113, 54], ⟨127, false, (64563/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [61, 79, 28, 107, 112, 42, 14], ⟨278, true, (158829/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [62, 80, 29, 108, 23, 91, 45], ⟨378, true, (131447/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [61, 75, 35, 42, 117, 21, 103], ⟨237, true, (63001/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,2, true⟩, [61, 90, 100, 0, 74, 72], ⟨27, false, (282043/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [62, 91, 101, 1, 21, 93], ⟨157, true, (20597/200000)⟩⟩]
def state7 : List Endpoint := [⟨157, true, (20597/200000)⟩, ⟨27, false, (282043/500000)⟩, ⟨237, true, (63001/500000)⟩, ⟨378, true, (131447/1000000)⟩, ⟨278, true, (158829/1000000)⟩, ⟨127, false, (64563/100000)⟩, ⟨247, true, (63803/500000)⟩, ⟨678, true, (123797/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [63, 92, 102, 2, 43, 42, 81], ⟨179, true, (95681/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [63, 92, 102, 108, 19, 90, 0], ⟨679, true, (120947/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [63, 36, 100, 109, 121, 117, 112], ⟨16, true, (116269/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [63, 18, 104, 54, 24, 88, 84], ⟨569, true, (91237/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [63, 86, 22, 10, 123, 30, 114], ⟨17, true, (16223/100000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [63, 1, 103, 108, 28, 109], ⟨246, true, (125189/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [11, 20, 106, 107, 58, 102, 38], ⟨346, true, (157367/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [62, 7, 37, 99, 102, 93, 90], ⟨478, true, (56471/500000)⟩⟩]
def state8 : List Endpoint := [⟨478, true, (56471/500000)⟩, ⟨346, true, (157367/1000000)⟩, ⟨246, true, (125189/1000000)⟩, ⟨17, true, (16223/100000)⟩, ⟨569, true, (91237/500000)⟩, ⟨16, true, (116269/1000000)⟩, ⟨679, true, (120947/1000000)⟩, ⟨179, true, (95681/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨478, true, (56471/500000)⟩, ⟨346, true, (157367/1000000)⟩, ⟨246, true, (125189/1000000)⟩, ⟨17, true, (16223/100000)⟩, ⟨569, true, (91237/500000)⟩, ⟨16, true, (116269/1000000)⟩, ⟨679, true, (120947/1000000)⟩, ⟨27, false, (282043/500000)⟩, ⟨378, true, (131447/1000000)⟩, ⟨278, true, (158829/1000000)⟩, ⟨127, false, (64563/100000)⟩, ⟨247, true, (63803/500000)⟩, ⟨678, true, (123797/1000000)⟩, ⟨156, true, (807/4000)⟩, ⟨467, true, (49017/500000)⟩, ⟨356, false, (561931/1000000)⟩, ⟨56, true, (171659/1000000)⟩, ⟨167, true, (13009/100000)⟩, ⟨368, true, (32327/250000)⟩, ⟨235, true, (301413/1000000)⟩, ⟨38, true, (298813/1000000)⟩, ⟨46, true, (60039/500000)⟩, ⟨149, true, (99033/1000000)⟩, ⟨59, true, (1717/15625)⟩, ⟨248, true, (27177/250000)⟩, ⟨158, false, (196235072879/250000000000)⟩, ⟨135, false, (216853/250000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨123, false, (81298053931/125000000000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (820319853019/1000000000000)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨13, false, (81297539141/125000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (46689811811/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25743655491/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (33147/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 24, 32, 35, 47, 48, 54, 55, 62, 63, 64, 65, 66, 67, 68, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 108, 109, 110, 111, 114, 115, 116, 117, 118, 120, 122, 123, 124, 126, 127, 128] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [15, 47, 56, 58, 60, 13], ⟨157, true, (114319/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [26, 46, 47, 0, 77, 76, 21], ⟨37, true, (165527/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [27, 47, 48, 1, 18, 7, 73], ⟨67, true, (26269/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [28, 48, 49, 2, 22, 73, 71], ⟨237, true, (13973/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [29, 49, 50, 3, 63, 61, 22], ⟨367, true, (4813/40000)⟩⟩, ⟨.polynomial 46, [81, 43], ⟨58, true, (194839/500000)⟩⟩, ⟨.polynomial 47, [3, 53], ⟨35, true, (352463/500000)⟩⟩, ⟨.polynomial 48, [71, 21], ⟨124, true, (174471/250000)⟩⟩]
def state9 : List Endpoint := [⟨124, true, (174471/250000)⟩, ⟨35, true, (352463/500000)⟩, ⟨58, true, (194839/500000)⟩, ⟨367, true, (4813/40000)⟩, ⟨237, true, (13973/100000)⟩, ⟨67, true, (26269/250000)⟩, ⟨37, true, (165527/500000)⟩, ⟨157, true, (114319/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 49, [72, 22], ⟨249, true, (174471/250000)⟩⟩, ⟨.polynomial 50, [86, 30, 11], ⟨24, true, (338267/1000000)⟩⟩, ⟨.polynomial 51, [87, 7, 74], ⟨27, true, (72769/250000)⟩⟩, ⟨.polynomial 52, [85, 32, 12], ⟨34, true, (74089/200000)⟩⟩, ⟨.polynomial 53, [86, 17, 69], ⟨13, true, (302269/1000000)⟩⟩, ⟨.polynomial 54, [87, 84, 31], ⟨38, true, (78827/250000)⟩⟩, ⟨.polynomial 55, [87, 17, 64], ⟨14, true, (34823/100000)⟩⟩, ⟨.polynomial 56, [11, 81, 73], ⟨235, true, (32573/100000)⟩⟩]
def state10 : List Endpoint := [⟨235, true, (32573/100000)⟩, ⟨14, true, (34823/100000)⟩, ⟨38, true, (78827/250000)⟩, ⟨13, true, (302269/1000000)⟩, ⟨34, true, (74089/200000)⟩, ⟨27, true, (72769/250000)⟩, ⟨24, true, (338267/1000000)⟩, ⟨249, true, (174471/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [27, 82, 69], ⟨245, true, (156803/500000)⟩⟩, ⟨.polynomial 58, [83, 26, 63], ⟨258, true, (344829/1000000)⟩⟩, ⟨.polynomial 59, [85, 81, 22], ⟨259, true, (184237/500000)⟩⟩, ⟨.polynomial 60, [84, 83, 36], ⟨127, true, (31609/100000)⟩⟩, ⟨.polynomial 61, [84, 83, 26], ⟨279, true, (306947/1000000)⟩⟩, ⟨.polynomial 62, [79, 16, 68], ⟨356, true, (12253/40000)⟩⟩, ⟨.polynomial 63, [72, 22, 67], ⟨148, true, (149471/500000)⟩⟩, ⟨.polynomial 64, [22, 69, 68], ⟨158, true, (300319/1000000)⟩⟩]
def state11 : List Endpoint := [⟨158, true, (300319/1000000)⟩, ⟨148, true, (149471/500000)⟩, ⟨356, true, (12253/40000)⟩, ⟨279, true, (306947/1000000)⟩, ⟨127, true, (31609/100000)⟩, ⟨259, true, (184237/500000)⟩, ⟨258, true, (344829/1000000)⟩, ⟨245, true, (156803/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 65, [71, 70, 36], ⟨568, true, (309797/1000000)⟩⟩, ⟨.polynomial 1, [18, 97, 12, 48, 62], ⟨15, true, (15051/125000)⟩⟩, ⟨.polynomial 2, [19, 97, 100, 20, 64], ⟨56, true, (179891/1000000)⟩⟩, ⟨.polynomial 3, [97, 51, 95, 19, 55], ⟨234, true, (113673/1000000)⟩⟩, ⟨.polynomial 4, [11, 91, 19, 95, 57], ⟨246, true, (126541/1000000)⟩⟩, ⟨.polynomial 5, [22, 90, 15, 91, 70], ⟨358, true, (8193/62500)⟩⟩, ⟨.polynomial 6, [17, 0, 16, 90, 70], ⟨138, true, (111717/500000)⟩⟩, ⟨.polynomial 7, [21, 81, 104, 23, 66], ⟨247, true, (64259/500000)⟩⟩]
def state12 : List Endpoint := [⟨247, true, (64259/500000)⟩, ⟨138, true, (111717/500000)⟩, ⟨358, true, (8193/62500)⟩, ⟨246, true, (126541/1000000)⟩, ⟨234, true, (113673/1000000)⟩, ⟨56, true, (179891/1000000)⟩, ⟨15, true, (15051/125000)⟩, ⟨568, true, (309797/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 66, [20, 9, 17, 93, 59], ⟨48, true, (164339/1000000)⟩⟩, ⟨.polynomial 8, [5, 10, 25, 94, 60], ⟨248, true, (5677/50000)⟩⟩, ⟨.polynomial 10, [27, 81, 7, 92, 49], ⟨57, true, (146437/1000000)⟩⟩, ⟨.polynomial 12, [113, 57, 107, 27, 70], ⟨129, true, (24711/250000)⟩⟩, ⟨.polynomial 14, [23, 84, 108, 96, 70], ⟨139, true, (56573/500000)⟩⟩, ⟨.polynomial 16, [28, 85, 1, 88, 66], ⟨149, true, (99673/1000000)⟩⟩, ⟨.polynomial 17, [30, 24, 15, 117, 4, 25, 79], ⟨128, true, (344519/1000000)⟩⟩, ⟨.polynomial 67, [106, 25, 14, 118, 21, 113, 79], ⟨268, true, (103991/1000000)⟩⟩]
def state13 : List Endpoint := [⟨268, true, (103991/1000000)⟩, ⟨128, true, (344519/1000000)⟩, ⟨149, true, (99673/1000000)⟩, ⟨139, true, (56573/500000)⟩, ⟨129, true, (24711/250000)⟩, ⟨57, true, (146437/1000000)⟩, ⟨248, true, (5677/50000)⟩, ⟨48, true, (164339/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 21, [32, 111, 17, 117, 6, 45, 68], ⟨46, true, (126413/1000000)⟩⟩, ⟨.polynomial 22, [18, 30, 2, 114, 7, 44, 72], ⟨78, true, (157299/1000000)⟩⟩, ⟨.polynomial 28, [116, 24, 113, 26, 28, 109, 85], ⟨368, true, (132877/1000000)⟩⟩, ⟨.polynomial 30, [36, 43, 13, 116, 29, 96, 76], ⟨347, true, (28331/200000)⟩⟩, ⟨.polynomial 32, [37, 89, 14, 47, 30, 43, 77], ⟨137, true, (143689/1000000)⟩⟩, ⟨.polynomial 34, [122, 4, 16], ⟨24, true, (172977/500000)⟩⟩, ⟨.polynomial 68, [123, 117, 6], ⟨28, true, (289991/1000000)⟩⟩, ⟨.polynomial 35, [121, 118, 4], ⟨38, true, (318877/1000000)⟩⟩]
def state14 : List Endpoint := [⟨38, true, (318877/1000000)⟩, ⟨28, true, (289991/1000000)⟩, ⟨24, true, (172977/500000)⟩, ⟨137, true, (143689/1000000)⟩, ⟨347, true, (28331/200000)⟩, ⟨368, true, (132877/1000000)⟩, ⟨78, true, (157299/1000000)⟩, ⟨46, true, (126413/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨38, true, (318877/1000000)⟩, ⟨28, true, (289991/1000000)⟩, ⟨24, true, (172977/500000)⟩, ⟨137, true, (143689/1000000)⟩, ⟨347, true, (28331/200000)⟩, ⟨78, true, (157299/1000000)⟩, ⟨268, true, (103991/1000000)⟩, ⟨149, true, (99673/1000000)⟩, ⟨139, true, (56573/500000)⟩, ⟨57, true, (146437/1000000)⟩, ⟨248, true, (5677/50000)⟩, ⟨48, true, (164339/1000000)⟩, ⟨247, true, (64259/500000)⟩, ⟨138, true, (111717/500000)⟩, ⟨358, true, (8193/62500)⟩, ⟨246, true, (126541/1000000)⟩, ⟨56, true, (179891/1000000)⟩, ⟨15, true, (15051/125000)⟩, ⟨568, true, (309797/1000000)⟩, ⟨158, true, (300319/1000000)⟩, ⟨148, true, (149471/500000)⟩, ⟨356, true, (12253/40000)⟩, ⟨279, true, (306947/1000000)⟩, ⟨127, true, (31609/100000)⟩, ⟨259, true, (184237/500000)⟩, ⟨258, true, (344829/1000000)⟩, ⟨235, true, (32573/100000)⟩, ⟨14, true, (34823/100000)⟩, ⟨13, true, (302269/1000000)⟩, ⟨249, true, (174471/250000)⟩, ⟨124, true, (174471/250000)⟩, ⟨35, true, (352463/500000)⟩, ⟨367, true, (4813/40000)⟩, ⟨67, true, (26269/250000)⟩, ⟨37, true, (165527/500000)⟩, ⟨157, true, (114319/1000000)⟩, ⟨478, true, (56471/500000)⟩, ⟨17, true, (16223/100000)⟩, ⟨16, true, (116269/1000000)⟩, ⟨27, false, (282043/500000)⟩, ⟨378, true, (131447/1000000)⟩, ⟨127, false, (64563/100000)⟩, ⟨158, false, (196235072879/250000000000)⟩, ⟨135, false, (216853/250000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨123, false, (81298053931/125000000000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨13, false, (81297539141/125000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (46689811811/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25743655491/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (33147/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 6, 8, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 35, 39, 40, 41, 43, 45, 46, 47, 48, 51, 53, 55, 56, 58, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 125, 126, 127] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 37, [9, 5, 62], ⟨58, true, (6199/15625)⟩⟩, ⟨.polynomial 39, [13, 81, 70], ⟨245, true, (157259/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [41, 80, 35, 91, 2, 84, 42], ⟨368, true, (68289/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [61, 9, 88, 92, 30, 33, 23], ⟨146, true, (376769/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [62, 10, 89, 93, 41, 27, 65], ⟨167, true, (144507/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [61, 26, 21, 93, 91, 13, 69], ⟨169, true, (48589/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, true⟩, [62, 79, 15, 40, 66, 65], ⟨27, false, (562593/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [63, 80, 16, 41, 93, 15, 71], ⟨179, true, (96401/1000000)⟩⟩]
def state15 : List Endpoint := [⟨179, true, (96401/1000000)⟩, ⟨27, false, (562593/1000000)⟩, ⟨169, true, (48589/500000)⟩, ⟨167, true, (144507/1000000)⟩, ⟨146, true, (376769/1000000)⟩, ⟨368, true, (68289/500000)⟩, ⟨245, true, (157259/500000)⟩, ⟨58, true, (6199/15625)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [63, 80, 46, 96, 19, 83, 28], ⟨468, true, (132649/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [63, 6, 94, 97, 40, 8], ⟨56, true, (181051/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [64, 7, 95, 98, 66, 24], ⟨356, false, (560761/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [65, 8, 96, 99, 98, 15, 47], ⟨467, true, (104273/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [66, 9, 97, 100, 29, 86, 31], ⟨156, true, (210551/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [66, 82, 22, 100, 14, 23, 38], ⟨278, true, (10531/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [67, 83, 23, 101, 99, 5, 32], ⟨678, true, (26127/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [67, 81, 52, 102, 17, 45], ⟨247, true, (129471/1000000)⟩⟩]
def state16 : List Endpoint := [⟨247, true, (129471/1000000)⟩, ⟨678, true, (26127/200000)⟩, ⟨278, true, (10531/62500)⟩, ⟨156, true, (210551/1000000)⟩, ⟨467, true, (104273/1000000)⟩, ⟨356, false, (560761/1000000)⟩, ⟨56, true, (181051/1000000)⟩, ⟨468, true, (132649/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [68, 82, 53, 103, 16, 91, 29], ⟨378, true, (68597/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [66, 89, 96, 100, 39, 88, 9], ⟨679, true, (124079/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [66, 14, 97, 33, 47, 25], ⟨469, true, (31529/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [67, 15, 98, 34, 43, 86, 83], ⟨569, true, (211757/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [68, 86, 43, 4, 44, 87, 84], ⟨579, true, (122313/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [68, 2, 98, 36, 111, 48, 107], ⟨16, true, (120097/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [69, 87, 44, 6, 112, 49, 108], ⟨17, true, (91217/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [69, 3, 100, 104, 21, 52], ⟨246, true, (25331/200000)⟩⟩]
def state17 : List Endpoint := [⟨246, true, (25331/200000)⟩, ⟨17, true, (91217/500000)⟩, ⟨16, true, (120097/1000000)⟩, ⟨579, true, (122313/1000000)⟩, ⟨569, true, (211757/1000000)⟩, ⟨469, true, (31529/100000)⟩, ⟨679, true, (124079/1000000)⟩, ⟨378, true, (68597/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨246, true, (25331/200000)⟩, ⟨17, true, (91217/500000)⟩, ⟨16, true, (120097/1000000)⟩, ⟨579, true, (122313/1000000)⟩, ⟨569, true, (211757/1000000)⟩, ⟨679, true, (124079/1000000)⟩, ⟨378, true, (68597/500000)⟩, ⟨678, true, (26127/200000)⟩, ⟨278, true, (10531/62500)⟩, ⟨156, true, (210551/1000000)⟩, ⟨467, true, (104273/1000000)⟩, ⟨356, false, (560761/1000000)⟩, ⟨56, true, (181051/1000000)⟩, ⟨27, false, (562593/1000000)⟩, ⟨169, true, (48589/500000)⟩, ⟨167, true, (144507/1000000)⟩, ⟨368, true, (68289/500000)⟩, ⟨38, true, (318877/1000000)⟩, ⟨137, true, (143689/1000000)⟩, ⟨78, true, (157299/1000000)⟩, ⟨149, true, (99673/1000000)⟩, ⟨139, true, (56573/500000)⟩, ⟨248, true, (5677/50000)⟩, ⟨148, true, (149471/500000)⟩, ⟨356, true, (12253/40000)⟩, ⟨235, true, (32573/100000)⟩, ⟨13, true, (302269/1000000)⟩, ⟨124, true, (174471/250000)⟩, ⟨35, true, (352463/500000)⟩, ⟨367, true, (4813/40000)⟩, ⟨157, true, (114319/1000000)⟩, ⟨478, true, (56471/500000)⟩, ⟨127, false, (64563/100000)⟩, ⟨158, false, (196235072879/250000000000)⟩, ⟨135, false, (216853/250000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨123, false, (81298053931/125000000000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (46689811811/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25743655491/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (33147/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 17, 18, 19, 21, 24, 27, 29, 31, 32, 34, 44, 45, 50, 52, 54, 55, 56, 59, 60, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [37, 4, 67, 71, 39, 60, 20], ⟨146, false, (626723/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [33, 16, 69, 70, 23, 24, 32], ⟨468, true, (34967/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [36, 32, 20, 65, 67, 60, 25], ⟨478, true, (2877/25000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [14, 56, 32, 66, 31, 15], ⟨57, true, (29387/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [15, 57, 33, 67, 68, 13], ⟨157, true, (116017/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [16, 58, 34, 68, 26, 59, 19], ⟨179, true, (48517/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [5, 21, 16, 62, 33, 6], ⟨247, true, (134907/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [40, 58, 59, 2, 35, 33, 24], ⟨37, true, (35243/100000)⟩⟩]
def state18 : List Endpoint := [⟨37, true, (35243/100000)⟩, ⟨247, true, (134907/1000000)⟩, ⟨179, true, (48517/500000)⟩, ⟨157, true, (116017/1000000)⟩, ⟨57, true, (29387/200000)⟩, ⟨478, true, (2877/25000)⟩, ⟨468, true, (34967/250000)⟩, ⟨146, false, (626723/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [41, 59, 60, 3, 20, 10, 83], ⟨67, true, (53321/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [42, 60, 61, 4, 34, 83, 81], ⟨237, true, (142611/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [43, 61, 62, 5, 34, 72, 26], ⟨367, true, (24943/200000)⟩⟩, ⟨.polynomial 47, [2, 64], ⟨35, true, (176623/250000)⟩⟩, ⟨.polynomial 48, [80, 22], ⟨124, true, (704123/1000000)⟩⟩, ⟨.polynomial 49, [81, 23], ⟨249, true, (704123/1000000)⟩⟩, ⟨.polynomial 53, [92, 16, 76], ⟨13, true, (306097/1000000)⟩⟩, ⟨.polynomial 54, [93, 90, 31], ⟨38, true, (161289/500000)⟩⟩]
def state19 : List Endpoint := [⟨38, true, (161289/500000)⟩, ⟨13, true, (306097/1000000)⟩, ⟨249, true, (704123/1000000)⟩, ⟨124, true, (704123/1000000)⟩, ⟨35, true, (176623/250000)⟩, ⟨367, true, (24943/200000)⟩, ⟨237, true, (142611/1000000)⟩, ⟨67, true, (53321/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 55, [93, 17, 72], ⟨14, true, (184217/500000)⟩⟩, ⟨.polynomial 69, [13, 36, 69], ⟨58, true, (198617/500000)⟩⟩, ⟨.polynomial 56, [8, 88, 81], ⟨235, true, (328611/1000000)⟩⟩, ⟨.polynomial 57, [12, 89, 78], ⟨245, true, (320907/1000000)⟩⟩, ⟨.polynomial 58, [90, 28, 72], ⟨258, true, (5539/15625)⟩⟩, ⟨.polynomial 59, [92, 88, 25], ⟨259, true, (397757/1000000)⟩⟩, ⟨.polynomial 60, [91, 90, 37], ⟨127, true, (330507/1000000)⟩⟩, ⟨.polynomial 61, [91, 90, 28], ⟨279, true, (310079/1000000)⟩⟩]
def state20 : List Endpoint := [⟨279, true, (310079/1000000)⟩, ⟨127, true, (330507/1000000)⟩, ⟨259, true, (397757/1000000)⟩, ⟨258, true, (5539/15625)⟩, ⟨245, true, (320907/1000000)⟩, ⟨235, true, (328611/1000000)⟩, ⟨58, true, (198617/500000)⟩, ⟨14, true, (184217/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 62, [87, 13, 77], ⟨356, true, (62143/200000)⟩⟩, ⟨.polynomial 63, [81, 22, 76], ⟨148, true, (7527/25000)⟩⟩, ⟨.polynomial 65, [79, 78, 33], ⟨568, true, (63327/200000)⟩⟩, ⟨.polynomial 2, [15, 102, 105, 9, 72], ⟨56, true, (18139/100000)⟩⟩, ⟨.polynomial 3, [102, 50, 100, 15, 64], ⟨234, true, (4639/40000)⟩⟩, ⟨.polynomial 4, [9, 96, 15, 100, 66], ⟨246, true, (64117/500000)⟩⟩, ⟨.polynomial 70, [111, 93, 22, 11, 76], ⟨237, true, (28697/200000)⟩⟩, ⟨.polynomial 5, [19, 96, 15, 97, 78], ⟨358, true, (66221/500000)⟩⟩]
def state21 : List Endpoint := [⟨358, true, (66221/500000)⟩, ⟨237, true, (28697/200000)⟩, ⟨246, true, (64117/500000)⟩, ⟨234, true, (4639/40000)⟩, ⟨56, true, (18139/100000)⟩, ⟨568, true, (63327/200000)⟩, ⟨148, true, (7527/25000)⟩, ⟨356, true, (62143/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨358, true, (66221/500000)⟩, ⟨237, true, (28697/200000)⟩, ⟨246, true, (64117/500000)⟩, ⟨234, true, (4639/40000)⟩, ⟨56, true, (18139/100000)⟩, ⟨568, true, (63327/200000)⟩, ⟨148, true, (7527/25000)⟩, ⟨356, true, (62143/200000)⟩, ⟨279, true, (310079/1000000)⟩, ⟨127, true, (330507/1000000)⟩, ⟨259, true, (397757/1000000)⟩, ⟨258, true, (5539/15625)⟩, ⟨14, true, (184217/500000)⟩, ⟨38, true, (161289/500000)⟩, ⟨13, true, (306097/1000000)⟩, ⟨249, true, (704123/1000000)⟩, ⟨124, true, (704123/1000000)⟩, ⟨35, true, (176623/250000)⟩, ⟨367, true, (24943/200000)⟩, ⟨67, true, (53321/500000)⟩, ⟨37, true, (35243/100000)⟩, ⟨179, true, (48517/500000)⟩, ⟨478, true, (2877/25000)⟩, ⟨468, true, (34967/250000)⟩, ⟨146, false, (626723/1000000)⟩, ⟨17, true, (91217/500000)⟩, ⟨579, true, (122313/1000000)⟩, ⟨378, true, (68597/500000)⟩, ⟨467, true, (104273/1000000)⟩, ⟨356, false, (560761/1000000)⟩, ⟨27, false, (562593/1000000)⟩, ⟨149, true, (99673/1000000)⟩, ⟨158, false, (196235072879/250000000000)⟩, ⟨135, false, (216853/250000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨123, false, (81298053931/125000000000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (46689811811/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25743655491/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (33147/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 29, 30, 31, 33, 35, 38, 42, 43, 45, 52, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 6, [14, 0, 13, 63, 45], ⟨138, true, (57147/250000)⟩⟩, ⟨.polynomial 8, [4, 7, 17, 65, 35], ⟨248, true, (115281/1000000)⟩⟩, ⟨.polynomial 71, [18, 30, 4, 57, 26], ⟨247, true, (136179/1000000)⟩⟩, ⟨.polynomial 10, [20, 55, 7, 65, 32], ⟨57, true, (147251/1000000)⟩⟩, ⟨.polynomial 12, [83, 35, 79, 20, 46], ⟨129, true, (49849/500000)⟩⟩, ⟨.polynomial 14, [19, 58, 80, 68, 46], ⟨139, true, (113693/1000000)⟩⟩, ⟨.polynomial 16, [21, 59, 1, 62, 42], ⟨149, true, (1257/12500)⟩⟩, ⟨.polynomial 67, [77, 20, 12, 87, 18, 84, 52], ⟨268, true, (5327/50000)⟩⟩]
def state22 : List Endpoint := [⟨268, true, (5327/50000)⟩, ⟨149, true, (1257/12500)⟩, ⟨139, true, (113693/1000000)⟩, ⟨129, true, (49849/500000)⟩, ⟨57, true, (147251/1000000)⟩, ⟨247, true, (136179/1000000)⟩, ⟨248, true, (115281/1000000)⟩, ⟨138, true, (57147/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 72, [14, 28, 7, 84, 72, 33, 42], ⟨78, true, (82863/500000)⟩⟩, ⟨.polynomial 30, [26, 31, 9, 85, 22, 67, 49], ⟨347, true, (72283/500000)⟩⟩, ⟨.polynomial 73, [26, 36, 3, 79, 5, 68, 47], ⟨157, true, (59789/500000)⟩⟩, ⟨.polynomial 32, [28, 61, 11, 36, 24, 0, 51], ⟨137, true, (75101/500000)⟩⟩, ⟨.polynomial 68, [90, 86, 4], ⟨28, true, (14627/50000)⟩⟩, ⟨.polynomial 37, [9, 4, 64], ⟨58, true, (405977/1000000)⟩⟩, ⟨.polynomial 38, [15, 83, 76], ⟨235, true, (65897/200000)⟩⟩, ⟨.polynomial 39, [12, 84, 73], ⟨245, true, (322179/1000000)⟩⟩]
def state23 : List Endpoint := [⟨245, true, (322179/1000000)⟩, ⟨235, true, (65897/200000)⟩, ⟨58, true, (405977/1000000)⟩, ⟨28, true, (14627/50000)⟩, ⟨137, true, (75101/500000)⟩, ⟨157, true, (59789/500000)⟩, ⟨347, true, (72283/500000)⟩, ⟨78, true, (82863/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 74, [54, 13, 71], ⟨127, false, (64479/100000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [47, 84, 36, 95, 30, 88, 44], ⟨368, true, (8641/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [65, 10, 92, 96, 30, 34, 24], ⟨146, true, (383389/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [66, 11, 93, 97, 44, 28, 69], ⟨167, true, (151271/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [65, 27, 24, 97, 95, 14, 73], ⟨169, true, (97327/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, true⟩, [66, 83, 17, 41, 70, 69], ⟨27, false, (70287/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [67, 84, 18, 42, 102, 7], ⟨237, true, (899/6250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [67, 5, 97, 100, 40, 9], ⟨56, true, (182827/1000000)⟩⟩]
def state24 : List Endpoint := [⟨56, true, (182827/1000000)⟩, ⟨237, true, (899/6250)⟩, ⟨27, false, (70287/125000)⟩, ⟨169, true, (97327/1000000)⟩, ⟨167, true, (151271/1000000)⟩, ⟨146, true, (383389/1000000)⟩, ⟨368, true, (8641/62500)⟩, ⟨127, false, (64479/100000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [68, 6, 98, 101, 69, 24], ⟨356, false, (560539/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [69, 7, 99, 102, 101, 15, 47], ⟨467, true, (105103/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [69, 84, 22, 102, 13, 24, 37], ⟨278, true, (85707/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [70, 85, 23, 103, 101, 50, 32], ⟨678, true, (16643/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [70, 83, 53, 104, 41, 92, 27], ⟨378, true, (138293/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [68, 90, 97, 101, 37, 89, 50], ⟨679, true, (124617/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [68, 11, 98, 32, 45, 23], ⟨469, true, (80909/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [69, 12, 99, 33, 41, 87, 84], ⟨569, true, (226689/1000000)⟩⟩]
def state25 : List Endpoint := [⟨569, true, (226689/1000000)⟩, ⟨469, true, (80909/250000)⟩, ⟨679, true, (124617/1000000)⟩, ⟨378, true, (138293/1000000)⟩, ⟨678, true, (16643/125000)⟩, ⟨278, true, (85707/500000)⟩, ⟨467, true, (105103/1000000)⟩, ⟨356, false, (560539/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [70, 87, 41, 29, 42, 88, 85], ⟨579, true, (125429/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [70, 2, 99, 35, 112, 45, 108], ⟨16, true, (61121/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [71, 88, 42, 31, 113, 46, 109], ⟨17, true, (95249/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [71, 3, 101, 105, 19, 50], ⟨246, true, (64197/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [72, 4, 102, 106, 74, 95, 29], ⟨146, false, (156653/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [20, 17, 104, 105, 35, 43, 59], ⟨468, true, (70977/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [71, 27, 26, 100, 102, 95, 44], ⟨478, true, (115309/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [14, 91, 57, 101, 56, 15], ⟨57, true, (36887/250000)⟩⟩]
def state26 : List Endpoint := [⟨57, true, (36887/250000)⟩, ⟨478, true, (115309/1000000)⟩, ⟨468, true, (70977/500000)⟩, ⟨146, false, (156653/250000)⟩, ⟨246, true, (64197/500000)⟩, ⟨17, true, (95249/500000)⟩, ⟨16, true, (61121/500000)⟩, ⟨579, true, (125429/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨57, true, (36887/250000)⟩, ⟨478, true, (115309/1000000)⟩, ⟨468, true, (70977/500000)⟩, ⟨146, false, (156653/250000)⟩, ⟨246, true, (64197/500000)⟩, ⟨17, true, (95249/500000)⟩, ⟨16, true, (61121/500000)⟩, ⟨579, true, (125429/1000000)⟩, ⟨569, true, (226689/1000000)⟩, ⟨679, true, (124617/1000000)⟩, ⟨378, true, (138293/1000000)⟩, ⟨678, true, (16643/125000)⟩, ⟨278, true, (85707/500000)⟩, ⟨467, true, (105103/1000000)⟩, ⟨356, false, (560539/1000000)⟩, ⟨56, true, (182827/1000000)⟩, ⟨237, true, (899/6250)⟩, ⟨27, false, (70287/125000)⟩, ⟨169, true, (97327/1000000)⟩, ⟨167, true, (151271/1000000)⟩, ⟨368, true, (8641/62500)⟩, ⟨157, true, (59789/500000)⟩, ⟨78, true, (82863/500000)⟩, ⟨149, true, (1257/12500)⟩, ⟨139, true, (113693/1000000)⟩, ⟨248, true, (115281/1000000)⟩, ⟨356, true, (62143/200000)⟩, ⟨38, true, (161289/500000)⟩, ⟨13, true, (306097/1000000)⟩, ⟨124, true, (704123/1000000)⟩, ⟨35, true, (176623/250000)⟩, ⟨367, true, (24943/200000)⟩, ⟨158, false, (196235072879/250000000000)⟩, ⟨135, false, (216853/250000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨123, false, (81298053931/125000000000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (46689811811/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25743655491/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (33147/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 29, 31, 33, 34, 38, 47, 53, 54, 56, 57, 58, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [14, 52, 31, 62, 24, 53, 18], ⟨179, true, (97151/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 20, 14, 56, 30, 5], ⟨247, true, (137159/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [34, 52, 53, 23, 32, 30, 29], ⟨37, true, (178023/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [35, 53, 54, 24, 18, 9, 77], ⟨67, true, (107107/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [36, 54, 55, 25, 30, 65, 24], ⟨367, true, (125689/1000000)⟩⟩, ⟨.polynomial 47, [1, 57], ⟨35, true, (706957/1000000)⟩⟩, ⟨.polynomial 48, [73, 19], ⟨124, true, (704953/1000000)⟩⟩, ⟨.polynomial 49, [74, 20], ⟨249, true, (704953/1000000)⟩⟩]
def state27 : List Endpoint := [⟨249, true, (704953/1000000)⟩, ⟨124, true, (704953/1000000)⟩, ⟨35, true, (706957/1000000)⟩, ⟨367, true, (125689/1000000)⟩, ⟨67, true, (107107/1000000)⟩, ⟨37, true, (178023/500000)⟩, ⟨247, true, (137159/1000000)⟩, ⟨179, true, (97151/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 53, [85, 14, 69], ⟨13, true, (154121/500000)⟩⟩, ⟨.polynomial 54, [86, 83, 29], ⟨38, true, (10133/31250)⟩⟩, ⟨.polynomial 55, [86, 15, 65], ⟨14, true, (188249/500000)⟩⟩, ⟨.polynomial 69, [11, 33, 62], ⟨58, true, (203137/500000)⟩⟩, ⟨.polynomial 56, [28, 81, 74], ⟨235, true, (4123/12500)⟩⟩, ⟨.polynomial 57, [11, 82, 71], ⟨245, true, (323159/1000000)⟩⟩, ⟨.polynomial 58, [83, 26, 65], ⟨258, true, (178707/500000)⟩⟩, ⟨.polynomial 59, [85, 81, 23], ⟨259, true, (412689/1000000)⟩⟩]
def state28 : List Endpoint := [⟨259, true, (412689/1000000)⟩, ⟨258, true, (178707/500000)⟩, ⟨245, true, (323159/1000000)⟩, ⟨235, true, (4123/12500)⟩, ⟨58, true, (203137/500000)⟩, ⟨14, true, (188249/500000)⟩, ⟨38, true, (10133/31250)⟩, ⟨13, true, (154121/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 60, [84, 83, 35], ⟨127, true, (337271/1000000)⟩⟩, ⟨.polynomial 61, [84, 83, 26], ⟨279, true, (310617/1000000)⟩⟩, ⟨.polynomial 62, [80, 13, 70], ⟨356, true, (311689/1000000)⟩⟩, ⟨.polynomial 63, [74, 20, 69], ⟨148, true, (301309/1000000)⟩⟩, ⟨.polynomial 65, [72, 71, 31], ⟨568, true, (39893/125000)⟩⟩, ⟨.polynomial 2, [15, 95, 98, 9, 65], ⟨56, true, (22869/125000)⟩⟩, ⟨.polynomial 3, [95, 47, 93, 15, 57], ⟨234, true, (116647/1000000)⟩⟩, ⟨.polynomial 4, [9, 89, 15, 93, 59], ⟨246, true, (6431/50000)⟩⟩]
def state29 : List Endpoint := [⟨246, true, (6431/50000)⟩, ⟨234, true, (116647/1000000)⟩, ⟨56, true, (22869/125000)⟩, ⟨568, true, (39893/125000)⟩, ⟨148, true, (301309/1000000)⟩, ⟨356, true, (311689/1000000)⟩, ⟨279, true, (310617/1000000)⟩, ⟨127, true, (337271/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 70, [104, 86, 21, 11, 69], ⟨237, true, (1817/12500)⟩⟩, ⟨.polynomial 5, [19, 89, 15, 90, 71], ⟨358, true, (132767/1000000)⟩⟩, ⟨.polynomial 6, [17, 0, 16, 89, 71], ⟨138, true, (229977/1000000)⟩⟩, ⟨.polynomial 8, [4, 7, 20, 91, 61], ⟨248, true, (7227/62500)⟩⟩, ⟨.polynomial 71, [21, 41, 4, 83, 31], ⟨247, true, (34333/250000)⟩⟩, ⟨.polynomial 10, [23, 81, 7, 91, 43], ⟨57, true, (73823/500000)⟩⟩, ⟨.polynomial 12, [109, 53, 105, 23, 72], ⟨129, true, (99911/1000000)⟩⟩, ⟨.polynomial 14, [22, 84, 106, 94, 72], ⟨139, true, (57/500)⟩⟩]
def state30 : List Endpoint := [⟨139, true, (57/500)⟩, ⟨129, true, (99911/1000000)⟩, ⟨57, true, (73823/500000)⟩, ⟨247, true, (34333/250000)⟩, ⟨248, true, (7227/62500)⟩, ⟨138, true, (229977/1000000)⟩, ⟨358, true, (132767/1000000)⟩, ⟨237, true, (1817/12500)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 16, [24, 85, 1, 88, 68], ⟨149, true, (100691/1000000)⟩⟩, ⟨.polynomial 67, [103, 23, 12, 113, 18, 110, 78], ⟨268, true, (53651/500000)⟩⟩, ⟨.polynomial 72, [14, 31, 7, 110, 98, 39, 68], ⟨78, true, (168079/1000000)⟩⟩, ⟨.polynomial 30, [29, 36, 9, 111, 25, 93, 75], ⟨347, true, (36259/250000)⟩⟩, ⟨.polynomial 73, [29, 43, 3, 105, 5, 94, 73], ⟨157, true, (61119/500000)⟩⟩, ⟨.polynomial 32, [31, 87, 11, 42, 27, 0, 77], ⟨137, true, (152817/1000000)⟩⟩, ⟨.polynomial 68, [116, 112, 4], ⟨28, true, (146651/500000)⟩⟩, ⟨.polynomial 37, [9, 4, 90], ⟨58, true, (16349/40000)⟩⟩]
def state31 : List Endpoint := [⟨58, true, (16349/40000)⟩, ⟨28, true, (146651/500000)⟩, ⟨137, true, (152817/1000000)⟩, ⟨157, true, (61119/500000)⟩, ⟨347, true, (36259/250000)⟩, ⟨78, true, (168079/1000000)⟩, ⟨268, true, (53651/500000)⟩, ⟨149, true, (100691/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨58, true, (16349/40000)⟩, ⟨28, true, (146651/500000)⟩, ⟨137, true, (152817/1000000)⟩, ⟨157, true, (61119/500000)⟩, ⟨347, true, (36259/250000)⟩, ⟨78, true, (168079/1000000)⟩, ⟨268, true, (53651/500000)⟩, ⟨149, true, (100691/1000000)⟩, ⟨139, true, (57/500)⟩, ⟨57, true, (73823/500000)⟩, ⟨247, true, (34333/250000)⟩, ⟨248, true, (7227/62500)⟩, ⟨138, true, (229977/1000000)⟩, ⟨358, true, (132767/1000000)⟩, ⟨237, true, (1817/12500)⟩, ⟨246, true, (6431/50000)⟩, ⟨56, true, (22869/125000)⟩, ⟨568, true, (39893/125000)⟩, ⟨148, true, (301309/1000000)⟩, ⟨356, true, (311689/1000000)⟩, ⟨279, true, (310617/1000000)⟩, ⟨127, true, (337271/1000000)⟩, ⟨259, true, (412689/1000000)⟩, ⟨258, true, (178707/500000)⟩, ⟨14, true, (188249/500000)⟩, ⟨38, true, (10133/31250)⟩, ⟨13, true, (154121/500000)⟩, ⟨249, true, (704953/1000000)⟩, ⟨124, true, (704953/1000000)⟩, ⟨35, true, (706957/1000000)⟩, ⟨367, true, (125689/1000000)⟩, ⟨67, true, (107107/1000000)⟩, ⟨37, true, (178023/500000)⟩, ⟨179, true, (97151/1000000)⟩, ⟨478, true, (115309/1000000)⟩, ⟨468, true, (70977/500000)⟩, ⟨17, true, (95249/500000)⟩, ⟨378, true, (138293/1000000)⟩, ⟨27, false, (70287/125000)⟩, ⟨158, false, (196235072879/250000000000)⟩, ⟨135, false, (216853/250000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨123, false, (81298053931/125000000000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (46689811811/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25743655491/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (33147/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 41, 42, 45, 50, 57, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 38, [14, 76, 69], ⟨235, true, (2071/6250)⟩⟩, ⟨.polynomial 39, [11, 77, 66], ⟨245, true, (80833/250000)⟩⟩, ⟨.polynomial 74, [47, 12, 64], ⟨127, false, (643637/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [41, 77, 34, 88, 28, 81, 40], ⟨368, true, (138739/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [58, 10, 85, 89, 28, 32, 22], ⟨146, true, (77073/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [59, 11, 86, 90, 41, 26, 62], ⟨167, true, (154151/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [58, 25, 22, 90, 88, 14, 66], ⟨169, true, (97429/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, true⟩, [59, 76, 16, 39, 63, 62], ⟨27, false, (70269/125000)⟩⟩]
def state32 : List Endpoint := [⟨27, false, (70269/125000)⟩, ⟨169, true, (97429/1000000)⟩, ⟨167, true, (154151/1000000)⟩, ⟨146, true, (77073/200000)⟩, ⟨368, true, (138739/1000000)⟩, ⟨127, false, (643637/1000000)⟩, ⟨245, true, (80833/250000)⟩, ⟨235, true, (2071/6250)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [60, 77, 17, 40, 95, 7], ⟨237, true, (2281/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [60, 5, 90, 93, 38, 9], ⟨56, true, (36671/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [61, 6, 91, 94, 62, 23], ⟨356, false, (112097/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [62, 7, 92, 95, 94, 15, 45], ⟨467, true, (52609/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [62, 77, 21, 95, 13, 23, 35], ⟨278, true, (86083/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [63, 78, 22, 96, 94, 48, 30], ⟨678, true, (26791/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [63, 76, 50, 97, 39, 85, 26], ⟨378, true, (138673/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [61, 83, 90, 94, 35, 82, 48], ⟨679, true, (124711/1000000)⟩⟩]
def state33 : List Endpoint := [⟨679, true, (124711/1000000)⟩, ⟨378, true, (138673/1000000)⟩, ⟨678, true, (26791/200000)⟩, ⟨278, true, (86083/500000)⟩, ⟨467, true, (52609/500000)⟩, ⟨356, false, (112097/200000)⟩, ⟨56, true, (36671/200000)⟩, ⟨237, true, (2281/15625)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [61, 11, 91, 31, 43, 23], ⟨469, true, (162829/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [62, 12, 92, 32, 39, 80, 77], ⟨569, true, (116981/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [63, 80, 39, 28, 40, 81, 78], ⟨579, true, (63509/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [63, 2, 92, 34, 105, 43, 101], ⟨16, true, (61549/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [64, 81, 40, 30, 106, 44, 102], ⟨17, true, (193527/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [64, 3, 94, 98, 19, 48], ⟨246, true, (64321/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [65, 4, 95, 99, 67, 88, 29], ⟨146, false, (156649/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [20, 17, 97, 98, 34, 41, 57], ⟨468, true, (142261/1000000)⟩⟩]
def state34 : List Endpoint := [⟨468, true, (142261/1000000)⟩, ⟨146, false, (156649/250000)⟩, ⟨246, true, (64321/500000)⟩, ⟨17, true, (193527/1000000)⟩, ⟨16, true, (61549/500000)⟩, ⟨579, true, (63509/500000)⟩, ⟨569, true, (116981/500000)⟩, ⟨469, true, (162829/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [64, 27, 26, 93, 95, 88, 42], ⟨478, true, (115333/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [14, 84, 55, 94, 54, 15], ⟨57, true, (147727/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [15, 85, 56, 95, 34, 86, 19], ⟨179, true, (97219/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 21, 15, 89, 55, 5], ⟨247, true, (34367/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [67, 85, 86, 31, 57, 54, 53], ⟨37, true, (14319/40000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [68, 86, 87, 32, 19, 9, 110], ⟨67, true, (107271/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [69, 87, 88, 33, 49, 98, 26], ⟨367, true, (126033/1000000)⟩⟩, ⟨.polynomial 47, [1, 90], ⟨35, true, (707121/1000000)⟩⟩]
def state35 : List Endpoint := [⟨35, true, (707121/1000000)⟩, ⟨367, true, (126033/1000000)⟩, ⟨67, true, (107271/1000000)⟩, ⟨37, true, (14319/40000)⟩, ⟨247, true, (34367/250000)⟩, ⟨179, true, (97219/1000000)⟩, ⟨57, true, (147727/1000000)⟩, ⟨478, true, (115333/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨35, true, (707121/1000000)⟩, ⟨367, true, (126033/1000000)⟩, ⟨67, true, (107271/1000000)⟩, ⟨37, true, (14319/40000)⟩, ⟨247, true, (34367/250000)⟩, ⟨179, true, (97219/1000000)⟩, ⟨57, true, (147727/1000000)⟩, ⟨478, true, (115333/1000000)⟩, ⟨468, true, (142261/1000000)⟩, ⟨146, false, (156649/250000)⟩, ⟨17, true, (193527/1000000)⟩, ⟨16, true, (61549/500000)⟩, ⟨579, true, (63509/500000)⟩, ⟨569, true, (116981/500000)⟩, ⟨679, true, (124711/1000000)⟩, ⟨378, true, (138673/1000000)⟩, ⟨678, true, (26791/200000)⟩, ⟨278, true, (86083/500000)⟩, ⟨467, true, (52609/500000)⟩, ⟨356, false, (112097/200000)⟩, ⟨237, true, (2281/15625)⟩, ⟨27, false, (70269/125000)⟩, ⟨167, true, (154151/1000000)⟩, ⟨368, true, (138739/1000000)⟩, ⟨78, true, (168079/1000000)⟩, ⟨149, true, (100691/1000000)⟩, ⟨248, true, (7227/62500)⟩, ⟨158, false, (196235072879/250000000000)⟩, ⟨135, false, (216853/250000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨123, false, (81298053931/125000000000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (46689811811/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25743655491/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (33147/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 24, 26, 28, 37, 39, 43, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 48, [62, 18], ⟨124, true, (176267/250000)⟩⟩, ⟨.polynomial 49, [63, 19], ⟨249, true, (176267/250000)⟩⟩, ⟨.polynomial 53, [74, 13, 58], ⟨13, true, (154549/500000)⟩⟩, ⟨.polynomial 54, [75, 72, 26], ⟨38, true, (324739/1000000)⟩⟩, ⟨.polynomial 55, [75, 14, 54], ⟨14, true, (379527/1000000)⟩⟩, ⟨.polynomial 69, [11, 29, 51], ⟨58, true, (204403/500000)⟩⟩, ⟨.polynomial 56, [26, 70, 63], ⟨235, true, (20749/62500)⟩⟩, ⟨.polynomial 57, [11, 71, 60], ⟨245, true, (80867/250000)⟩⟩]
def state36 : List Endpoint := [⟨245, true, (80867/250000)⟩, ⟨235, true, (20749/62500)⟩, ⟨58, true, (204403/500000)⟩, ⟨14, true, (379527/1000000)⟩, ⟨38, true, (324739/1000000)⟩, ⟨13, true, (154549/500000)⟩, ⟨249, true, (176267/250000)⟩, ⟨124, true, (176267/250000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 58, [72, 25, 54], ⟨258, true, (179083/500000)⟩⟩, ⟨.polynomial 59, [74, 70, 22], ⟨259, true, (209981/500000)⟩⟩, ⟨.polynomial 60, [73, 72, 32], ⟨127, true, (340151/1000000)⟩⟩, ⟨.polynomial 61, [73, 72, 25], ⟨279, true, (310711/1000000)⟩⟩, ⟨.polynomial 62, [69, 13, 59], ⟨356, true, (312033/1000000)⟩⟩, ⟨.polynomial 63, [63, 20, 58], ⟨148, true, (301333/1000000)⟩⟩, ⟨.polynomial 65, [61, 60, 30], ⟨568, true, (63991/200000)⟩⟩, ⟨.polynomial 2, [15, 84, 87, 9, 54], ⟨56, true, (36679/200000)⟩⟩]
def state37 : List Endpoint := [⟨56, true, (36679/200000)⟩, ⟨568, true, (63991/200000)⟩, ⟨148, true, (301333/1000000)⟩, ⟨356, true, (312033/1000000)⟩, ⟨279, true, (310711/1000000)⟩, ⟨127, true, (340151/1000000)⟩, ⟨259, true, (209981/500000)⟩, ⟨258, true, (179083/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 3, [84, 42, 82, 15, 46], ⟨234, true, (14597/125000)⟩⟩, ⟨.polynomial 4, [9, 78, 15, 82, 48], ⟨246, true, (128673/1000000)⟩⟩, ⟨.polynomial 70, [93, 75, 21, 11, 58], ⟨237, true, (73489/500000)⟩⟩, ⟨.polynomial 5, [19, 78, 15, 79, 60], ⟨358, true, (2076/15625)⟩⟩, ⟨.polynomial 6, [17, 0, 16, 78, 60], ⟨138, true, (46083/200000)⟩⟩, ⟨.polynomial 8, [4, 7, 20, 80, 50], ⟨248, true, (115693/1000000)⟩⟩, ⟨.polynomial 71, [21, 40, 4, 72, 31], ⟨247, true, (34373/250000)⟩⟩, ⟨.polynomial 10, [23, 70, 7, 80, 42], ⟨57, true, (147761/1000000)⟩⟩]
def state38 : List Endpoint := [⟨57, true, (147761/1000000)⟩, ⟨247, true, (34373/250000)⟩, ⟨248, true, (115693/1000000)⟩, ⟨138, true, (46083/200000)⟩, ⟨358, true, (2076/15625)⟩, ⟨237, true, (73489/500000)⟩, ⟨246, true, (128673/1000000)⟩, ⟨234, true, (14597/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 12, [98, 49, 94, 23, 61], ⟨129, true, (99941/1000000)⟩⟩, ⟨.polynomial 14, [22, 73, 95, 83, 61], ⟨139, true, (57061/500000)⟩⟩, ⟨.polynomial 16, [24, 74, 1, 77, 57], ⟨149, true, (100709/1000000)⟩⟩, ⟨.polynomial 67, [92, 23, 12, 102, 18, 99, 67], ⟨268, true, (53761/500000)⟩⟩, ⟨.polynomial 72, [14, 31, 7, 99, 87, 38, 57], ⟨78, true, (84563/500000)⟩⟩, ⟨.polynomial 30, [29, 36, 9, 100, 25, 82, 64], ⟨347, true, (145141/1000000)⟩⟩, ⟨.polynomial 73, [29, 42, 3, 94, 5, 83, 62], ⟨157, true, (123539/1000000)⟩⟩, ⟨.polynomial 32, [31, 76, 11, 41, 27, 0, 66], ⟨137, true, (15389/100000)⟩⟩]
def state39 : List Endpoint := [⟨137, true, (15389/100000)⟩, ⟨157, true, (123539/1000000)⟩, ⟨347, true, (145141/1000000)⟩, ⟨78, true, (84563/500000)⟩, ⟨268, true, (53761/500000)⟩, ⟨149, true, (100709/1000000)⟩, ⟨139, true, (57061/500000)⟩, ⟨129, true, (99941/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 68, [105, 101, 4], ⟨28, true, (146761/500000)⟩⟩, ⟨.polynomial 37, [9, 4, 79], ⟨58, true, (409887/1000000)⟩⟩, ⟨.polynomial 38, [15, 98, 91], ⟨235, true, (166489/500000)⟩⟩, ⟨.polynomial 39, [12, 99, 88], ⟨245, true, (80873/250000)⟩⟩, ⟨.polynomial 74, [69, 13, 86], ⟨127, false, (643477/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [58, 99, 39, 110, 33, 103, 52], ⟨368, true, (138893/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [80, 10, 107, 111, 33, 37, 24], ⟨146, true, (386031/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [81, 11, 108, 112, 49, 28, 84], ⟨167, true, (38821/250000)⟩⟩]
def state40 : List Endpoint := [⟨167, true, (38821/250000)⟩, ⟨146, true, (386031/1000000)⟩, ⟨368, true, (138893/1000000)⟩, ⟨127, false, (643477/1000000)⟩, ⟨245, true, (80873/250000)⟩, ⟨235, true, (166489/500000)⟩, ⟨58, true, (409887/1000000)⟩, ⟨28, true, (146761/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [80, 27, 24, 112, 110, 14, 88], ⟨169, true, (19493/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, true⟩, [81, 98, 17, 44, 85, 84], ⟨27, false, (56211/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [82, 99, 18, 45, 117, 7], ⟨237, true, (36847/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [82, 5, 112, 115, 43, 9], ⟨56, true, (183573/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [83, 6, 113, 116, 84, 24], ⟨356, false, (560469/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [84, 7, 114, 117, 116, 15, 52], ⟨467, true, (105239/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [84, 99, 22, 117, 13, 24, 37], ⟨278, true, (86171/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [85, 100, 23, 118, 116, 55, 32], ⟨678, true, (67069/500000)⟩⟩]
def state41 : List Endpoint := [⟨678, true, (67069/500000)⟩, ⟨278, true, (86171/500000)⟩, ⟨467, true, (105239/1000000)⟩, ⟨356, false, (560469/1000000)⟩, ⟨56, true, (183573/1000000)⟩, ⟨237, true, (36847/250000)⟩, ⟨27, false, (56211/100000)⟩, ⟨169, true, (19493/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨678, true, (67069/500000)⟩, ⟨278, true, (86171/500000)⟩, ⟨467, true, (105239/1000000)⟩, ⟨356, false, (560469/1000000)⟩, ⟨56, true, (183573/1000000)⟩, ⟨237, true, (36847/250000)⟩, ⟨27, false, (56211/100000)⟩, ⟨169, true, (19493/200000)⟩, ⟨167, true, (38821/250000)⟩, ⟨146, true, (386031/1000000)⟩, ⟨368, true, (138893/1000000)⟩, ⟨127, false, (643477/1000000)⟩, ⟨245, true, (80873/250000)⟩, ⟨137, true, (15389/100000)⟩, ⟨157, true, (123539/1000000)⟩, ⟨78, true, (84563/500000)⟩, ⟨149, true, (100709/1000000)⟩, ⟨139, true, (57061/500000)⟩, ⟨247, true, (34373/250000)⟩, ⟨248, true, (115693/1000000)⟩, ⟨138, true, (46083/200000)⟩, ⟨246, true, (128673/1000000)⟩, ⟨148, true, (301333/1000000)⟩, ⟨356, true, (312033/1000000)⟩, ⟨279, true, (310711/1000000)⟩, ⟨127, true, (340151/1000000)⟩, ⟨259, true, (209981/500000)⟩, ⟨14, true, (379527/1000000)⟩, ⟨38, true, (324739/1000000)⟩, ⟨13, true, (154549/500000)⟩, ⟨249, true, (176267/250000)⟩, ⟨124, true, (176267/250000)⟩, ⟨35, true, (707121/1000000)⟩, ⟨367, true, (126033/1000000)⟩, ⟨179, true, (97219/1000000)⟩, ⟨478, true, (115333/1000000)⟩, ⟨17, true, (193527/1000000)⟩, ⟨158, false, (196235072879/250000000000)⟩, ⟨135, false, (216853/250000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨123, false, (81298053931/125000000000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (46689811811/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25743655491/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (33147/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 19, 21, 22, 25, 26, 27, 30, 34, 35, 36, 37, 38, 43, 44, 45, 46, 47, 48, 49, 53, 55, 58, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [47, 60, 36, 81, 28, 69, 20], ⟨378, true, (138787/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [45, 67, 74, 78, 25, 66, 35], ⟨679, true, (62367/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [45, 11, 75, 23, 32, 18], ⟨469, true, (163127/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [46, 12, 76, 24, 29, 64, 61], ⟨569, true, (118709/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [47, 64, 29, 22, 30, 65, 62], ⟨579, true, (7987/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [47, 2, 76, 26, 89, 32, 85], ⟨16, true, (123419/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [48, 65, 30, 24, 90, 33, 86], ⟨17, true, (24329/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [48, 3, 78, 82, 19, 37], ⟨246, true, (32169/250000)⟩⟩]
def state42 : List Endpoint := [⟨246, true, (32169/250000)⟩, ⟨17, true, (24329/125000)⟩, ⟨16, true, (123419/1000000)⟩, ⟨579, true, (7987/62500)⟩, ⟨569, true, (118709/500000)⟩, ⟨469, true, (163127/500000)⟩, ⟨679, true, (62367/500000)⟩, ⟨378, true, (138787/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [49, 4, 79, 83, 51, 72, 24], ⟨146, false, (313297/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [20, 17, 81, 82, 28, 31, 44], ⟨468, true, (142301/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [48, 24, 23, 77, 79, 72, 32], ⟨478, true, (14417/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [14, 68, 44, 78, 43, 15], ⟨57, true, (29559/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [15, 69, 45, 79, 29, 70, 19], ⟨179, true, (19449/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 21, 15, 73, 44, 5], ⟨247, true, (137517/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [51, 69, 70, 28, 46, 43, 42], ⟨37, true, (358717/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [52, 70, 71, 29, 19, 9, 94], ⟨67, true, (21467/200000)⟩⟩]
def state43 : List Endpoint := [⟨67, true, (21467/200000)⟩, ⟨37, true, (358717/1000000)⟩, ⟨247, true, (137517/1000000)⟩, ⟨179, true, (19449/200000)⟩, ⟨57, true, (29559/200000)⟩, ⟨478, true, (14417/125000)⟩, ⟨468, true, (142301/1000000)⟩, ⟨146, false, (313297/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [53, 71, 72, 30, 39, 82, 26], ⟨367, true, (63087/500000)⟩⟩, ⟨.polynomial 47, [1, 74], ⟨35, true, (141437/200000)⟩⟩, ⟨.polynomial 48, [90, 20], ⟨124, true, (705089/1000000)⟩⟩, ⟨.polynomial 49, [91, 21], ⟨249, true, (705089/1000000)⟩⟩, ⟨.polynomial 53, [102, 14, 86], ⟨13, true, (309419/1000000)⟩⟩, ⟨.polynomial 54, [103, 100, 31], ⟨38, true, (324893/1000000)⟩⟩, ⟨.polynomial 55, [103, 15, 82], ⟨14, true, (47579/125000)⟩⟩, ⟨.polynomial 69, [11, 38, 79], ⟨58, true, (409921/1000000)⟩⟩]
def state44 : List Endpoint := [⟨58, true, (409921/1000000)⟩, ⟨14, true, (47579/125000)⟩, ⟨38, true, (324893/1000000)⟩, ⟨13, true, (309419/1000000)⟩, ⟨249, true, (705089/1000000)⟩, ⟨124, true, (705089/1000000)⟩, ⟨35, true, (141437/200000)⟩, ⟨367, true, (63087/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨58, true, (409921/1000000)⟩, ⟨14, true, (47579/125000)⟩, ⟨38, true, (324893/1000000)⟩, ⟨13, true, (309419/1000000)⟩, ⟨249, true, (705089/1000000)⟩, ⟨124, true, (705089/1000000)⟩, ⟨35, true, (141437/200000)⟩, ⟨367, true, (63087/500000)⟩, ⟨67, true, (21467/200000)⟩, ⟨37, true, (358717/1000000)⟩, ⟨247, true, (137517/1000000)⟩, ⟨179, true, (19449/200000)⟩, ⟨478, true, (14417/125000)⟩, ⟨468, true, (142301/1000000)⟩, ⟨146, false, (313297/500000)⟩, ⟨17, true, (24329/125000)⟩, ⟨579, true, (7987/62500)⟩, ⟨569, true, (118709/500000)⟩, ⟨679, true, (62367/500000)⟩, ⟨378, true, (138787/1000000)⟩, ⟨678, true, (67069/500000)⟩, ⟨278, true, (86171/500000)⟩, ⟨467, true, (105239/1000000)⟩, ⟨356, false, (560469/1000000)⟩, ⟨237, true, (36847/250000)⟩, ⟨27, false, (56211/100000)⟩, ⟨167, true, (38821/250000)⟩, ⟨149, true, (100709/1000000)⟩, ⟨248, true, (115693/1000000)⟩, ⟨158, false, (196235072879/250000000000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨123, false, (81298053931/125000000000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (46689811811/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25743655491/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (33147/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 32, 40, 43, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 56, [24, 64, 57], ⟨235, true, (83347/250000)⟩⟩, ⟨.polynomial 57, [11, 65, 54], ⟨245, true, (323517/1000000)⟩⟩, ⟨.polynomial 58, [66, 23, 49], ⟨258, true, (179171/500000)⟩⟩, ⟨.polynomial 59, [68, 64, 20], ⟨259, true, (211709/500000)⟩⟩, ⟨.polynomial 60, [67, 66, 30], ⟨127, true, (85321/250000)⟩⟩, ⟨.polynomial 61, [67, 66, 23], ⟨279, true, (155367/500000)⟩⟩, ⟨.polynomial 62, [63, 13, 54], ⟨356, true, (156087/500000)⟩⟩, ⟨.polynomial 63, [58, 19, 53], ⟨148, true, (37667/125000)⟩⟩]
def state45 : List Endpoint := [⟨148, true, (37667/125000)⟩, ⟨356, true, (156087/500000)⟩, ⟨279, true, (155367/500000)⟩, ⟨127, true, (85321/250000)⟩, ⟨259, true, (211709/500000)⟩, ⟨258, true, (179171/500000)⟩, ⟨245, true, (323517/1000000)⟩, ⟨235, true, (83347/250000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 65, [56, 55, 28], ⟨568, true, (160069/500000)⟩⟩, ⟨.polynomial 2, [15, 78, 81, 9, 49], ⟨56, true, (183589/1000000)⟩⟩, ⟨.polynomial 3, [78, 38, 76, 15, 41], ⟨234, true, (116799/1000000)⟩⟩, ⟨.polynomial 4, [9, 72, 15, 76, 43], ⟨246, true, (64341/500000)⟩⟩, ⟨.polynomial 70, [87, 69, 21, 11, 53], ⟨237, true, (147843/1000000)⟩⟩, ⟨.polynomial 5, [19, 72, 15, 73, 55], ⟨358, true, (4153/31250)⟩⟩, ⟨.polynomial 6, [17, 0, 16, 72, 55], ⟨138, true, (230563/1000000)⟩⟩, ⟨.polynomial 8, [4, 7, 20, 74, 45], ⟨248, true, (115703/1000000)⟩⟩]
def state46 : List Endpoint := [⟨248, true, (115703/1000000)⟩, ⟨138, true, (230563/1000000)⟩, ⟨358, true, (4153/31250)⟩, ⟨237, true, (147843/1000000)⟩, ⟨246, true, (64341/500000)⟩, ⟨234, true, (116799/1000000)⟩, ⟨56, true, (183589/1000000)⟩, ⟨568, true, (160069/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 71, [21, 38, 4, 67, 30], ⟨247, true, (137521/1000000)⟩⟩, ⟨.polynomial 10, [23, 65, 7, 74, 40], ⟨57, true, (4619/31250)⟩⟩, ⟨.polynomial 12, [92, 45, 88, 23, 56], ⟨129, true, (49973/500000)⟩⟩, ⟨.polynomial 14, [22, 68, 89, 77, 56], ⟨139, true, (14271/125000)⟩⟩, ⟨.polynomial 16, [24, 69, 1, 72, 52], ⟨149, true, (12589/125000)⟩⟩, ⟨.polynomial 67, [86, 23, 12, 96, 18, 93, 62], ⟨268, true, (107577/1000000)⟩⟩, ⟨.polynomial 72, [14, 31, 7, 93, 81, 37, 52], ⟨78, true, (84759/500000)⟩⟩, ⟨.polynomial 30, [29, 35, 9, 94, 25, 76, 59], ⟨347, true, (36293/250000)⟩⟩]
def state47 : List Endpoint := [⟨347, true, (36293/250000)⟩, ⟨78, true, (84759/500000)⟩, ⟨268, true, (107577/1000000)⟩, ⟨149, true, (12589/125000)⟩, ⟨139, true, (14271/125000)⟩, ⟨129, true, (49973/500000)⟩, ⟨57, true, (4619/31250)⟩, ⟨247, true, (137521/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 73, [29, 40, 3, 88, 5, 77, 57], ⟨157, true, (24833/200000)⟩⟩, ⟨.polynomial 68, [98, 94, 3], ⟨28, true, (293577/1000000)⟩⟩, ⟨.polynomial 37, [8, 3, 73], ⟨58, true, (205163/500000)⟩⟩, ⟨.polynomial 38, [14, 91, 84], ⟨235, true, (333843/1000000)⟩⟩, ⟨.polynomial 74, [62, 11, 79], ⟨127, false, (80431/125000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [54, 91, 37, 102, 31, 95, 48], ⟨368, true, (138941/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [73, 8, 99, 103, 31, 35, 22], ⟨146, true, (386263/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [74, 9, 100, 104, 46, 26, 77], ⟨167, true, (155707/1000000)⟩⟩]
def state48 : List Endpoint := [⟨167, true, (155707/1000000)⟩, ⟨146, true, (386263/1000000)⟩, ⟨368, true, (138941/1000000)⟩, ⟨127, false, (80431/125000)⟩, ⟨235, true, (333843/1000000)⟩, ⟨58, true, (205163/500000)⟩, ⟨28, true, (293577/1000000)⟩, ⟨157, true, (24833/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [73, 25, 22, 104, 102, 12, 81], ⟨169, true, (2437/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, true⟩, [74, 90, 15, 42, 78, 77], ⟨27, false, (562093/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [75, 91, 16, 43, 109, 6], ⟨237, true, (148031/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [75, 5, 104, 107, 41, 8], ⟨56, true, (22957/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [76, 6, 105, 108, 77, 22], ⟨356, false, (35029/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [77, 7, 106, 109, 108, 13, 49], ⟨467, true, (26311/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [77, 91, 20, 109, 12, 22, 35], ⟨278, true, (8619/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [78, 92, 21, 110, 108, 52, 30], ⟨678, true, (5367/40000)⟩⟩]
def state49 : List Endpoint := [⟨678, true, (5367/40000)⟩, ⟨278, true, (8619/50000)⟩, ⟨467, true, (26311/250000)⟩, ⟨356, false, (35029/62500)⟩, ⟨56, true, (22957/125000)⟩, ⟨237, true, (148031/1000000)⟩, ⟨27, false, (562093/1000000)⟩, ⟨169, true, (2437/25000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨678, true, (5367/40000)⟩, ⟨278, true, (8619/50000)⟩, ⟨467, true, (26311/250000)⟩, ⟨356, false, (35029/62500)⟩, ⟨56, true, (22957/125000)⟩, ⟨237, true, (148031/1000000)⟩, ⟨27, false, (562093/1000000)⟩, ⟨169, true, (2437/25000)⟩, ⟨167, true, (155707/1000000)⟩, ⟨146, true, (386263/1000000)⟩, ⟨368, true, (138941/1000000)⟩, ⟨127, false, (80431/125000)⟩, ⟨157, true, (24833/200000)⟩, ⟨78, true, (84759/500000)⟩, ⟨149, true, (12589/125000)⟩, ⟨139, true, (14271/125000)⟩, ⟨247, true, (137521/1000000)⟩, ⟨248, true, (115703/1000000)⟩, ⟨138, true, (230563/1000000)⟩, ⟨246, true, (64341/500000)⟩, ⟨148, true, (37667/125000)⟩, ⟨356, true, (156087/500000)⟩, ⟨279, true, (155367/500000)⟩, ⟨127, true, (85321/250000)⟩, ⟨259, true, (211709/500000)⟩, ⟨14, true, (47579/125000)⟩, ⟨38, true, (324893/1000000)⟩, ⟨13, true, (309419/1000000)⟩, ⟨249, true, (705089/1000000)⟩, ⟨124, true, (705089/1000000)⟩, ⟨35, true, (141437/200000)⟩, ⟨367, true, (63087/500000)⟩, ⟨179, true, (19449/200000)⟩, ⟨478, true, (14417/125000)⟩, ⟨17, true, (24329/125000)⟩, ⟨158, false, (196235072879/250000000000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨123, false, (81298053931/125000000000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (46689811811/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25743655491/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (33147/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 17, 19, 20, 23, 24, 25, 28, 32, 33, 34, 35, 36, 41, 42, 43, 44, 45, 46, 47, 51, 52, 55, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [44, 57, 34, 77, 26, 65, 18], ⟨378, true, (5553/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [42, 63, 70, 74, 23, 62, 33], ⟨679, true, (124741/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [42, 11, 71, 21, 30, 16], ⟨469, true, (81613/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [43, 12, 72, 22, 27, 61, 58], ⟨569, true, (29879/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [44, 61, 27, 20, 28, 62, 59], ⟨579, true, (801/6250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [44, 2, 72, 24, 85, 30, 81], ⟨16, true, (123537/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [45, 62, 28, 22, 86, 31, 82], ⟨17, true, (195031/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [45, 3, 74, 78, 47, 67, 21], ⟨146, false, (626593/1000000)⟩⟩]
def state50 : List Endpoint := [⟨146, false, (626593/1000000)⟩, ⟨17, true, (195031/1000000)⟩, ⟨16, true, (123537/1000000)⟩, ⟨579, true, (801/6250)⟩, ⟨569, true, (29879/125000)⟩, ⟨469, true, (81613/250000)⟩, ⟨679, true, (124741/1000000)⟩, ⟨378, true, (5553/40000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [19, 16, 76, 77, 25, 28, 41], ⟨468, true, (35577/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [12, 63, 40, 72, 39, 13], ⟨57, true, (7391/50000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [13, 64, 41, 73, 25, 65, 17], ⟨179, true, (19451/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [3, 19, 13, 68, 40, 30], ⟨247, true, (137527/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [47, 64, 65, 24, 42, 39, 38], ⟨37, true, (179497/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [48, 65, 66, 25, 17, 7, 88], ⟨67, true, (53679/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [49, 66, 67, 26, 35, 76, 24], ⟨367, true, (63117/500000)⟩⟩, ⟨.polynomial 47, [1, 69], ⟨35, true, (88401/125000)⟩⟩]
def state51 : List Endpoint := [⟨35, true, (88401/125000)⟩, ⟨367, true, (63117/500000)⟩, ⟨67, true, (53679/500000)⟩, ⟨37, true, (179497/500000)⟩, ⟨247, true, (137527/1000000)⟩, ⟨179, true, (19451/200000)⟩, ⟨57, true, (7391/50000)⟩, ⟨468, true, (35577/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 48, [84, 18], ⟨124, true, (352547/500000)⟩⟩, ⟨.polynomial 49, [85, 19], ⟨249, true, (352547/500000)⟩⟩, ⟨.polynomial 53, [96, 12, 80], ⟨13, true, (309537/1000000)⟩⟩, ⟨.polynomial 54, [97, 94, 29], ⟨38, true, (324941/1000000)⟩⟩, ⟨.polynomial 55, [97, 13, 77], ⟨14, true, (381031/1000000)⟩⟩, ⟨.polynomial 69, [11, 34, 74], ⟨58, true, (205169/500000)⟩⟩, ⟨.polynomial 56, [27, 92, 85], ⟨235, true, (334031/1000000)⟩⟩, ⟨.polynomial 57, [11, 93, 82], ⟨245, true, (323527/1000000)⟩⟩]
def state52 : List Endpoint := [⟨245, true, (323527/1000000)⟩, ⟨235, true, (334031/1000000)⟩, ⟨58, true, (205169/500000)⟩, ⟨14, true, (381031/1000000)⟩, ⟨38, true, (324941/1000000)⟩, ⟨13, true, (309537/1000000)⟩, ⟨249, true, (352547/500000)⟩, ⟨124, true, (352547/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 58, [94, 25, 77], ⟨258, true, (17919/50000)⟩⟩, ⟨.polynomial 59, [96, 92, 21], ⟨259, true, (53129/125000)⟩⟩, ⟨.polynomial 60, [95, 94, 34], ⟨127, true, (341707/1000000)⟩⟩, ⟨.polynomial 61, [95, 94, 25], ⟨279, true, (310741/1000000)⟩⟩, ⟨.polynomial 62, [91, 13, 82], ⟨356, true, (156117/500000)⟩⟩, ⟨.polynomial 65, [83, 82, 29], ⟨568, true, (12807/40000)⟩⟩, ⟨.polynomial 2, [14, 105, 108, 8, 76], ⟨56, true, (183661/1000000)⟩⟩, ⟨.polynomial 3, [105, 48, 103, 14, 68], ⟨234, true, (116803/1000000)⟩⟩]
def state53 : List Endpoint := [⟨234, true, (116803/1000000)⟩, ⟨56, true, (183661/1000000)⟩, ⟨568, true, (12807/40000)⟩, ⟨356, true, (156117/500000)⟩, ⟨279, true, (310741/1000000)⟩, ⟨127, true, (341707/1000000)⟩, ⟨259, true, (53129/125000)⟩, ⟨258, true, (17919/50000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨234, true, (116803/1000000)⟩, ⟨56, true, (183661/1000000)⟩, ⟨568, true, (12807/40000)⟩, ⟨356, true, (156117/500000)⟩, ⟨279, true, (310741/1000000)⟩, ⟨127, true, (341707/1000000)⟩, ⟨259, true, (53129/125000)⟩, ⟨258, true, (17919/50000)⟩, ⟨245, true, (323527/1000000)⟩, ⟨235, true, (334031/1000000)⟩, ⟨14, true, (381031/1000000)⟩, ⟨38, true, (324941/1000000)⟩, ⟨13, true, (309537/1000000)⟩, ⟨249, true, (352547/500000)⟩, ⟨124, true, (352547/500000)⟩, ⟨35, true, (88401/125000)⟩, ⟨367, true, (63117/500000)⟩, ⟨67, true, (53679/500000)⟩, ⟨37, true, (179497/500000)⟩, ⟨179, true, (19451/200000)⟩, ⟨468, true, (35577/250000)⟩, ⟨146, false, (626593/1000000)⟩, ⟨17, true, (195031/1000000)⟩, ⟨579, true, (801/6250)⟩, ⟨378, true, (5553/40000)⟩, ⟨467, true, (26311/250000)⟩, ⟨356, false, (35029/62500)⟩, ⟨27, false, (562093/1000000)⟩, ⟨149, true, (12589/125000)⟩, ⟨148, true, (37667/125000)⟩, ⟨478, true, (14417/125000)⟩, ⟨158, false, (196235072879/250000000000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨123, false, (81298053931/125000000000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (46689811811/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (33147/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 27, 31, 34, 35, 38, 46, 52, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 4, [8, 62, 13, 66, 34], ⟨246, true, (32171/250000)⟩⟩, ⟨.polynomial 70, [77, 59, 19, 10, 44], ⟨237, true, (29643/200000)⟩⟩, ⟨.polynomial 5, [17, 62, 13, 63, 46], ⟨358, true, (66453/500000)⟩⟩, ⟨.polynomial 6, [15, 0, 14, 62, 46], ⟨138, true, (230611/1000000)⟩⟩, ⟨.polynomial 8, [4, 33, 18, 64, 36], ⟨248, true, (23141/200000)⟩⟩, ⟨.polynomial 71, [19, 30, 4, 58, 26], ⟨247, true, (17191/125000)⟩⟩, ⟨.polynomial 10, [21, 56, 7, 64, 32], ⟨57, true, (5913/40000)⟩⟩, ⟨.polynomial 12, [82, 35, 78, 21, 47], ⟨129, true, (99947/1000000)⟩⟩]
def state54 : List Endpoint := [⟨129, true, (99947/1000000)⟩, ⟨57, true, (5913/40000)⟩, ⟨247, true, (17191/125000)⟩, ⟨248, true, (23141/200000)⟩, ⟨138, true, (230611/1000000)⟩, ⟨358, true, (66453/500000)⟩, ⟨237, true, (29643/200000)⟩, ⟨246, true, (32171/250000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 14, [20, 59, 79, 67, 47], ⟨139, true, (22837/200000)⟩⟩, ⟨.polynomial 16, [22, 60, 1, 63, 43], ⟨149, true, (100713/1000000)⟩⟩, ⟨.polynomial 67, [76, 21, 12, 86, 17, 83, 53], ⟨268, true, (10759/100000)⟩⟩, ⟨.polynomial 72, [40, 29, 7, 83, 71, 33, 43], ⟨78, true, (169661/1000000)⟩⟩, ⟨.polynomial 30, [27, 42, 9, 84, 23, 67, 50], ⟨347, true, (72591/500000)⟩⟩, ⟨.polynomial 73, [27, 36, 3, 78, 5, 68, 48], ⟨157, true, (124463/1000000)⟩⟩, ⟨.polynomial 68, [88, 84, 3], ⟨28, true, (29359/100000)⟩⟩, ⟨.polynomial 37, [8, 3, 64], ⟨58, true, (205243/500000)⟩⟩]
def state55 : List Endpoint := [⟨58, true, (205243/500000)⟩, ⟨28, true, (29359/100000)⟩, ⟨157, true, (124463/1000000)⟩, ⟨347, true, (72591/500000)⟩, ⟨78, true, (169661/1000000)⟩, ⟨268, true, (10759/100000)⟩, ⟨149, true, (100713/1000000)⟩, ⟨139, true, (22837/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 38, [14, 81, 74], ⟨235, true, (66843/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [44, 80, 34, 91, 28, 84, 41], ⟨368, true, (138957/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [63, 7, 88, 92, 28, 32, 47], ⟨146, true, (77269/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [64, 8, 89, 93, 41, 24, 67], ⟨167, true, (155861/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 23, 21, 93, 91, 11, 71], ⟨169, true, (19497/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, true⟩, [64, 79, 14, 39, 68, 67], ⟨27, false, (562087/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [65, 80, 15, 40, 98, 5], ⟨237, true, (148291/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [65, 5, 93, 96, 38, 7], ⟨56, true, (91843/500000)⟩⟩]
def state56 : List Endpoint := [⟨56, true, (91843/500000)⟩, ⟨237, true, (148291/1000000)⟩, ⟨27, false, (562087/1000000)⟩, ⟨169, true, (19497/200000)⟩, ⟨167, true, (155861/1000000)⟩, ⟨146, true, (77269/200000)⟩, ⟨368, true, (138957/1000000)⟩, ⟨235, true, (66843/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [66, 6, 94, 97, 67, 21], ⟨356, false, (280231/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [67, 7, 95, 98, 97, 12, 55], ⟨467, true, (52623/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [67, 81, 19, 98, 11, 21, 33], ⟨278, true, (172389/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [68, 82, 20, 99, 97, 47, 29], ⟨678, true, (67091/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [68, 81, 50, 100, 39, 88, 24], ⟨378, true, (138837/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [66, 86, 93, 97, 33, 85, 48], ⟨679, true, (124743/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [66, 11, 94, 29, 43, 20], ⟨469, true, (326521/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [67, 12, 95, 30, 37, 85, 82], ⟨569, true, (239777/1000000)⟩⟩]
def state57 : List Endpoint := [⟨569, true, (239777/1000000)⟩, ⟨469, true, (326521/1000000)⟩, ⟨679, true, (124743/1000000)⟩, ⟨378, true, (138837/1000000)⟩, ⟨678, true, (67091/500000)⟩, ⟨278, true, (172389/1000000)⟩, ⟨467, true, (52623/500000)⟩, ⟨356, false, (280231/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [68, 85, 37, 26, 38, 86, 83], ⟨579, true, (128331/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [68, 2, 95, 32, 108, 43, 104], ⟨16, true, (123579/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [69, 86, 38, 28, 109, 44, 105], ⟨17, true, (7807/40000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [10, 85, 51, 93, 50, 11], ⟨57, true, (14783/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [11, 86, 52, 94, 27, 87, 15], ⟨179, true, (97259/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [68, 85, 86, 23, 52, 49, 48], ⟨37, true, (71819/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [69, 86, 87, 24, 14, 4, 108], ⟨67, true, (107367/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [70, 87, 88, 25, 42, 96, 21], ⟨367, true, (63131/500000)⟩⟩]
def state58 : List Endpoint := [⟨367, true, (63131/500000)⟩, ⟨67, true, (107367/1000000)⟩, ⟨37, true, (71819/200000)⟩, ⟨179, true, (97259/1000000)⟩, ⟨57, true, (14783/100000)⟩, ⟨17, true, (7807/40000)⟩, ⟨16, true, (123579/1000000)⟩, ⟨579, true, (128331/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨367, true, (63131/500000)⟩, ⟨67, true, (107367/1000000)⟩, ⟨37, true, (71819/200000)⟩, ⟨179, true, (97259/1000000)⟩, ⟨57, true, (14783/100000)⟩, ⟨17, true, (7807/40000)⟩, ⟨16, true, (123579/1000000)⟩, ⟨579, true, (128331/1000000)⟩, ⟨569, true, (239777/1000000)⟩, ⟨679, true, (124743/1000000)⟩, ⟨378, true, (138837/1000000)⟩, ⟨678, true, (67091/500000)⟩, ⟨278, true, (172389/1000000)⟩, ⟨467, true, (52623/500000)⟩, ⟨356, false, (280231/500000)⟩, ⟨237, true, (148291/1000000)⟩, ⟨27, false, (562087/1000000)⟩, ⟨167, true, (155861/1000000)⟩, ⟨368, true, (138957/1000000)⟩, ⟨78, true, (169661/1000000)⟩, ⟨149, true, (100713/1000000)⟩, ⟨129, true, (99947/1000000)⟩, ⟨248, true, (23141/200000)⟩, ⟨246, true, (32171/250000)⟩, ⟨468, true, (35577/250000)⟩, ⟨146, false, (626593/1000000)⟩, ⟨148, true, (37667/125000)⟩, ⟨478, true, (14417/125000)⟩, ⟨158, false, (196235072879/250000000000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨123, false, (81298053931/125000000000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (46689811811/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (33147/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 20, 22, 28, 30, 32, 35, 39, 60, 61, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 47, [1, 46], ⟨35, true, (707217/1000000)⟩⟩, ⟨.polynomial 48, [60, 14], ⟨124, true, (88137/125000)⟩⟩, ⟨.polynomial 49, [61, 15], ⟨249, true, (88137/125000)⟩⟩, ⟨.polynomial 53, [72, 9, 56], ⟨13, true, (309579/1000000)⟩⟩, ⟨.polynomial 54, [73, 70, 22], ⟨38, true, (324957/1000000)⟩⟩, ⟨.polynomial 55, [73, 10, 54], ⟨14, true, (15247/40000)⟩⟩, ⟨.polynomial 69, [10, 25, 51], ⟨58, true, (410491/1000000)⟩⟩, ⟨.polynomial 56, [22, 68, 61], ⟨235, true, (334291/1000000)⟩⟩]
def state59 : List Endpoint := [⟨235, true, (334291/1000000)⟩, ⟨58, true, (410491/1000000)⟩, ⟨14, true, (15247/40000)⟩, ⟨38, true, (324957/1000000)⟩, ⟨13, true, (309579/1000000)⟩, ⟨249, true, (88137/125000)⟩, ⟨124, true, (88137/125000)⟩, ⟨35, true, (707217/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 58, [69, 20, 53], ⟨258, true, (358389/1000000)⟩⟩, ⟨.polynomial 59, [71, 67, 17], ⟨259, true, (425777/1000000)⟩⟩, ⟨.polynomial 60, [70, 69, 27], ⟨127, true, (341861/1000000)⟩⟩, ⟨.polynomial 61, [70, 69, 20], ⟨279, true, (310743/1000000)⟩⟩, ⟨.polynomial 62, [66, 12, 58], ⟨356, true, (156131/500000)⟩⟩, ⟨.polynomial 65, [59, 58, 24], ⟨568, true, (160091/500000)⟩⟩, ⟨.polynomial 2, [13, 80, 83, 7, 52], ⟨56, true, (22961/125000)⟩⟩, ⟨.polynomial 3, [80, 37, 78, 13, 45], ⟨234, true, (29201/250000)⟩⟩]
def state60 : List Endpoint := [⟨234, true, (29201/250000)⟩, ⟨56, true, (22961/125000)⟩, ⟨568, true, (160091/500000)⟩, ⟨356, true, (156131/500000)⟩, ⟨279, true, (310743/1000000)⟩, ⟨127, true, (341861/1000000)⟩, ⟨259, true, (425777/1000000)⟩, ⟨258, true, (358389/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 70, [88, 70, 18, 8, 55], ⟨237, true, (74181/500000)⟩⟩, ⟨.polynomial 5, [16, 73, 12, 74, 57], ⟨358, true, (13291/100000)⟩⟩, ⟨.polynomial 6, [14, 0, 13, 73, 57], ⟨138, true, (57657/250000)⟩⟩, ⟨.polynomial 8, [3, 45, 17, 75, 48], ⟨248, true, (57853/500000)⟩⟩, ⟨.polynomial 71, [18, 33, 43, 69, 45], ⟨247, true, (137531/1000000)⟩⟩, ⟨.polynomial 10, [20, 67, 6, 75, 35], ⟨57, true, (147831/1000000)⟩⟩, ⟨.polynomial 67, [84, 17, 8, 94, 13, 91, 61], ⟨268, true, (107593/1000000)⟩⟩, ⟨.polynomial 72, [49, 25, 4, 91, 79, 28, 52], ⟨78, true, (84857/500000)⟩⟩]
def state61 : List Endpoint := [⟨78, true, (84857/500000)⟩, ⟨268, true, (107593/1000000)⟩, ⟨57, true, (147831/1000000)⟩, ⟨247, true, (137531/1000000)⟩, ⟨248, true, (57853/500000)⟩, ⟨138, true, (57657/250000)⟩, ⟨358, true, (13291/100000)⟩, ⟨237, true, (74181/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 30, [23, 51, 6, 92, 19, 75, 59], ⟨347, true, (29037/200000)⟩⟩, ⟨.polynomial 73, [23, 32, 45, 86, 46, 76, 57], ⟨157, true, (124601/1000000)⟩⟩, ⟨.polynomial 68, [96, 92, 3], ⟨28, true, (293593/1000000)⟩⟩, ⟨.polynomial 37, [5, 3, 72], ⟨58, true, (82109/200000)⟩⟩, ⟨.polynomial 38, [11, 89, 82], ⟨235, true, (167181/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [45, 88, 30, 99, 24, 92, 39], ⟨368, true, (69481/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [71, 7, 96, 100, 24, 28, 56], ⟨146, true, (193187/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [72, 8, 97, 101, 36, 20, 75], ⟨167, true, (155917/1000000)⟩⟩]
def state62 : List Endpoint := [⟨167, true, (155917/1000000)⟩, ⟨146, true, (193187/500000)⟩, ⟨368, true, (69481/500000)⟩, ⟨235, true, (167181/500000)⟩, ⟨58, true, (82109/200000)⟩, ⟨28, true, (293593/1000000)⟩, ⟨157, true, (124601/1000000)⟩, ⟨347, true, (29037/200000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,2, true⟩, [71, 86, 10, 34, 75, 74], ⟨27, false, (112417/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [72, 87, 11, 35, 105, 4], ⟨237, true, (148391/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [72, 4, 100, 103, 33, 6], ⟨56, true, (183697/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [73, 5, 101, 104, 103, 10, 62], ⟨467, true, (105247/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [73, 87, 14, 104, 9, 16, 27], ⟨278, true, (172391/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [74, 88, 15, 105, 103, 61, 23], ⟨678, true, (16773/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [74, 87, 43, 106, 33, 94, 19], ⟨378, true, (138841/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [73, 92, 99, 103, 27, 91, 42], ⟨679, true, (15593/125000)⟩⟩]
def state63 : List Endpoint := [⟨679, true, (15593/125000)⟩, ⟨378, true, (138841/1000000)⟩, ⟨678, true, (16773/125000)⟩, ⟨278, true, (172391/1000000)⟩, ⟨467, true, (105247/1000000)⟩, ⟨56, true, (183697/1000000)⟩, ⟨237, true, (148391/1000000)⟩, ⟨27, false, (112417/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨679, true, (15593/125000)⟩, ⟨378, true, (138841/1000000)⟩, ⟨678, true, (16773/125000)⟩, ⟨278, true, (172391/1000000)⟩, ⟨467, true, (105247/1000000)⟩, ⟨56, true, (183697/1000000)⟩, ⟨237, true, (148391/1000000)⟩, ⟨27, false, (112417/200000)⟩, ⟨167, true, (155917/1000000)⟩, ⟨146, true, (193187/500000)⟩, ⟨368, true, (69481/500000)⟩, ⟨157, true, (124601/1000000)⟩, ⟨78, true, (84857/500000)⟩, ⟨247, true, (137531/1000000)⟩, ⟨356, true, (156131/500000)⟩, ⟨279, true, (310743/1000000)⟩, ⟨127, true, (341861/1000000)⟩, ⟨259, true, (425777/1000000)⟩, ⟨14, true, (15247/40000)⟩, ⟨38, true, (324957/1000000)⟩, ⟨13, true, (309579/1000000)⟩, ⟨249, true, (88137/125000)⟩, ⟨124, true, (88137/125000)⟩, ⟨35, true, (707217/1000000)⟩, ⟨367, true, (63131/500000)⟩, ⟨356, false, (280231/500000)⟩, ⟨149, true, (100713/1000000)⟩, ⟨129, true, (99947/1000000)⟩, ⟨246, true, (32171/250000)⟩, ⟨146, false, (626593/1000000)⟩, ⟨148, true, (37667/125000)⟩, ⟨158, false, (196235072879/250000000000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (33147/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 16, 19, 27, 28, 29, 30, 34, 35, 36, 37, 38, 39, 40, 54, 60, 61, 63, 65, 66, 68, 69, 71, 72, 73, 78, 79, 80, 81, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [35, 9, 55, 28, 21, 26], ⟨469, true, (65309/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [36, 10, 56, 29, 18, 47, 44], ⟨569, true, (240117/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [37, 47, 18, 15, 19, 48, 45], ⟨579, true, (128411/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [37, 2, 56, 31, 68, 21, 64], ⟨16, true, (61797/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [38, 48, 19, 17, 69, 22, 65], ⟨17, true, (195227/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [30, 47, 29, 54, 28, 10], ⟨57, true, (147833/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [35, 14, 10, 51, 28, 34], ⟨247, true, (34383/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [38, 47, 48, 18, 30, 27, 26], ⟨37, true, (89783/250000)⟩⟩]
def state64 : List Endpoint := [⟨37, true, (89783/250000)⟩, ⟨247, true, (34383/250000)⟩, ⟨57, true, (147833/1000000)⟩, ⟨17, true, (195227/1000000)⟩, ⟨16, true, (61797/500000)⟩, ⟨579, true, (128411/1000000)⟩, ⟨569, true, (240117/1000000)⟩, ⟨469, true, (65309/200000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [39, 48, 49, 19, 13, 4, 68], ⟨67, true, (10737/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [40, 49, 50, 20, 23, 57, 19], ⟨367, true, (63137/500000)⟩⟩, ⟨.polynomial 47, [1, 52], ⟨35, true, (35361/50000)⟩⟩, ⟨.polynomial 48, [65, 15], ⟨124, true, (705097/1000000)⟩⟩, ⟨.polynomial 49, [66, 16], ⟨249, true, (705097/1000000)⟩⟩, ⟨.polynomial 53, [76, 9, 61], ⟨13, true, (154797/500000)⟩⟩, ⟨.polynomial 54, [77, 74, 24], ⟨38, true, (162481/500000)⟩⟩, ⟨.polynomial 55, [77, 10, 60], ⟨14, true, (381227/1000000)⟩⟩]
def state65 : List Endpoint := [⟨14, true, (381227/1000000)⟩, ⟨38, true, (162481/500000)⟩, ⟨13, true, (154797/500000)⟩, ⟨249, true, (705097/1000000)⟩, ⟨124, true, (705097/1000000)⟩, ⟨35, true, (35361/50000)⟩, ⟨367, true, (63137/500000)⟩, ⟨67, true, (10737/100000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 69, [10, 28, 57], ⟨58, true, (410547/1000000)⟩⟩, ⟨.polynomial 56, [23, 73, 66], ⟨235, true, (334391/1000000)⟩⟩, ⟨.polynomial 57, [11, 74, 65], ⟨245, true, (80883/250000)⟩⟩, ⟨.polynomial 58, [75, 22, 60], ⟨258, true, (358391/1000000)⟩⟩, ⟨.polynomial 59, [77, 73, 18], ⟨259, true, (426117/1000000)⟩⟩, ⟨.polynomial 60, [76, 75, 29], ⟨127, true, (341917/1000000)⟩⟩, ⟨.polynomial 61, [76, 75, 22], ⟨279, true, (38843/125000)⟩⟩, ⟨.polynomial 62, [72, 13, 65], ⟨356, true, (156137/500000)⟩⟩]
def state66 : List Endpoint := [⟨356, true, (156137/500000)⟩, ⟨279, true, (38843/125000)⟩, ⟨127, true, (341917/1000000)⟩, ⟨259, true, (426117/1000000)⟩, ⟨258, true, (358391/1000000)⟩, ⟨245, true, (80883/250000)⟩, ⟨235, true, (334391/1000000)⟩, ⟨58, true, (410547/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 65, [66, 65, 26], ⟨568, true, (40023/125000)⟩⟩, ⟨.polynomial 2, [14, 85, 88, 8, 61], ⟨56, true, (91849/500000)⟩⟩, ⟨.polynomial 4, [7, 79, 13, 83, 59], ⟨246, true, (25737/200000)⟩⟩, ⟨.polynomial 70, [93, 76, 19, 9, 64], ⟨237, true, (148417/1000000)⟩⟩, ⟨.polynomial 5, [17, 79, 13, 80, 66], ⟨358, true, (132911/1000000)⟩⟩, ⟨.polynomial 6, [15, 0, 14, 79, 66], ⟨138, true, (115317/500000)⟩⟩, ⟨.polynomial 10, [19, 72, 4, 79, 55], ⟨57, true, (73917/500000)⟩⟩, ⟨.polynomial 67, [88, 16, 6, 97, 11, 94, 68], ⟨268, true, (53797/500000)⟩⟩]
def state67 : List Endpoint := [⟨268, true, (53797/500000)⟩, ⟨57, true, (73917/500000)⟩, ⟨138, true, (115317/500000)⟩, ⟨358, true, (132911/1000000)⟩, ⟨237, true, (148417/1000000)⟩, ⟨246, true, (25737/200000)⟩, ⟨56, true, (91849/500000)⟩, ⟨568, true, (40023/125000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨268, true, (53797/500000)⟩, ⟨57, true, (73917/500000)⟩, ⟨138, true, (115317/500000)⟩, ⟨237, true, (148417/1000000)⟩, ⟨246, true, (25737/200000)⟩, ⟨356, true, (156137/500000)⟩, ⟨279, true, (38843/125000)⟩, ⟨127, true, (341917/1000000)⟩, ⟨259, true, (426117/1000000)⟩, ⟨14, true, (381227/1000000)⟩, ⟨38, true, (162481/500000)⟩, ⟨13, true, (154797/500000)⟩, ⟨249, true, (705097/1000000)⟩, ⟨124, true, (705097/1000000)⟩, ⟨35, true, (35361/50000)⟩, ⟨67, true, (10737/100000)⟩, ⟨37, true, (89783/250000)⟩, ⟨247, true, (34383/250000)⟩, ⟨17, true, (195227/1000000)⟩, ⟨579, true, (128411/1000000)⟩, ⟨378, true, (138841/1000000)⟩, ⟨27, false, (112417/200000)⟩, ⟨149, true, (100713/1000000)⟩, ⟨129, true, (99947/1000000)⟩, ⟨148, true, (37667/125000)⟩, ⟨158, false, (196235072879/250000000000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 4, 5, 8, 9, 10, 11, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 29, 33, 39, 58, 59, 62, 63, 64, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 72, [24, 16, 2, 52, 42, 18, 26], ⟨78, true, (169733/1000000)⟩⟩, ⟨.polynomial 73, [14, 20, 23, 47, 24, 40, 28], ⟨157, true, (24933/200000)⟩⟩, ⟨.polynomial 37, [3, 1, 35], ⟨58, true, (410567/1000000)⟩⟩, ⟨.polynomial 38, [6, 49, 44], ⟨235, true, (334417/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [25, 48, 19, 58, 14, 52, 24], ⟨368, true, (34741/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [36, 5, 55, 59, 14, 18, 29], ⟨146, true, (77277/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [36, 47, 7, 22, 62, 2], ⟨237, true, (37107/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [36, 2, 57, 60, 21, 4], ⟨56, true, (183701/1000000)⟩⟩]
def state68 : List Endpoint := [⟨56, true, (183701/1000000)⟩, ⟨237, true, (37107/250000)⟩, ⟨146, true, (77277/200000)⟩, ⟨368, true, (34741/250000)⟩, ⟨235, true, (334417/1000000)⟩, ⟨58, true, (410567/1000000)⟩, ⟨157, true, (24933/200000)⟩, ⟨78, true, (169733/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [36, 2, 53, 12, 20, 30], ⟨469, true, (65311/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [37, 3, 54, 13, 17, 47, 44], ⟨569, true, (15017/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [38, 47, 17, 27, 18, 48, 45], ⟨579, true, (128447/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [38, 2, 54, 15, 66, 20, 62], ⟨16, true, (309/2500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [39, 48, 18, 29, 67, 21, 63], ⟨17, true, (97623/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [38, 45, 46, 11, 27, 24, 23], ⟨37, true, (71829/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [39, 46, 47, 12, 6, 2, 64], ⟨67, true, (107371/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [40, 47, 48, 13, 20, 55, 10], ⟨367, true, (126279/1000000)⟩⟩]
def state69 : List Endpoint := [⟨367, true, (126279/1000000)⟩, ⟨67, true, (107371/1000000)⟩, ⟨37, true, (71829/200000)⟩, ⟨17, true, (97623/500000)⟩, ⟨16, true, (309/2500)⟩, ⟨579, true, (128447/1000000)⟩, ⟨569, true, (15017/62500)⟩, ⟨469, true, (65311/200000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨367, true, (126279/1000000)⟩, ⟨67, true, (107371/1000000)⟩, ⟨37, true, (71829/200000)⟩, ⟨17, true, (97623/500000)⟩, ⟨16, true, (309/2500)⟩, ⟨579, true, (128447/1000000)⟩, ⟨569, true, (15017/62500)⟩, ⟨237, true, (37107/250000)⟩, ⟨368, true, (34741/250000)⟩, ⟨279, true, (38843/125000)⟩, ⟨249, true, (705097/1000000)⟩, ⟨124, true, (705097/1000000)⟩, ⟨149, true, (100713/1000000)⟩, ⟨129, true, (99947/1000000)⟩, ⟨148, true, (37667/125000)⟩, ⟨158, false, (196235072879/250000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨35, false, (216853/250000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 9, 11, 22, 28, 29, 38, 39, 40, 41, 43, 46, 48, 49, 50, 51, 53, 55, 56, 57, 58, 59, 62, 63, 65, 66, 67, 68, 69, 71, 72] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 47, [1, 20], ⟨35, true, (707221/1000000)⟩⟩, ⟨.polynomial 53, [35, 5, 25], ⟨13, true, (387/1250)⟩⟩, ⟨.polynomial 54, [36, 33, 10], ⟨38, true, (81241/250000)⟩⟩, ⟨.polynomial 55, [36, 6, 25], ⟨14, true, (190623/500000)⟩⟩, ⟨.polynomial 56, [11, 32, 29], ⟨235, true, (83607/250000)⟩⟩, ⟨.polynomial 59, [34, 32, 11], ⟨259, true, (13321/31250)⟩⟩, ⟨.polynomial 62, [31, 6, 26], ⟨356, true, (312279/1000000)⟩⟩, ⟨.polynomial 70, [43, 32, 9, 2, 24], ⟨237, true, (74219/500000)⟩⟩]
def state70 : List Endpoint := [⟨237, true, (74219/500000)⟩, ⟨356, true, (312279/1000000)⟩, ⟨259, true, (13321/31250)⟩, ⟨235, true, (83607/250000)⟩, ⟨14, true, (190623/500000)⟩, ⟨38, true, (81241/250000)⟩, ⟨13, true, (387/1250)⟩, ⟨35, true, (707221/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 73, [19, 13, 20, 36, 21, 31, 24], ⟨157, true, (62347/500000)⟩⟩, ⟨.polynomial 38, [1, 37, 34], ⟨235, true, (167219/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [25, 28, 29, 1, 9, 8, 7], ⟨37, true, (7183/20000)⟩⟩]
def state71 : List Endpoint := [⟨37, true, (7183/20000)⟩, ⟨235, true, (167219/500000)⟩, ⟨157, true, (62347/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-81241/250000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-707221/1000000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-190623/500000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[1]), ((-167219/500000),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-705097/1000000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-13321/31250),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-37667/125000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-7183/20000),[])]
def factor13 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-312279/1000000),[])]
def factor14 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-38843/125000),[])]
def factor15 : Polynomial := [(1,[2]),(-1,[4])]
def factor16 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]),(-1,[3])]
def factor21 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation22
def factor22 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor23 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[7]), (1,[0])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state71, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (81241/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((81241/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (707221/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((707221/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (190623/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((190623/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (167219/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((167219/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (705097/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((705097/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (13321/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((13321/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (37667/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((37667/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (7183/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((7183/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (312279/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((312279/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (38843/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((38843/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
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
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.order.2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.depth_factors.1
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 2).2.1) (p.square 2).2.2.1
    change 0 ≤ (1-(X 2).1)*(X 2).2 at hExtra
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]

def terminalBox : Box := [((813/5000),(98587/200000)), ((12903/100000),(21151/40000)), ((277591/500000),(431153/500000)), ((42711/100000),(431153/500000)), ((555127/1000000),(431153/500000)), ((545027/1000000),(873203/1000000)), ((44371/200000),(275213/500000)), ((813/5000),(43949/100000)), ((439599/1000000),(77001/100000)), ((27051/62500),(193987/250000)), ((47481/62500),1), ((187807/1000000),(564513/1000000)), ((12903/100000),(436941/1000000)), ((763713/1000000),1)]

def box0 : Box := [((125103/1000000),(493651/1000000)), ((31007/250000),(266487/500000)), ((545447/1000000),(433501/500000)), ((212331/500000),(216853/250000)), ((5503/10000),(216853/250000)), ((535519/1000000),(874897/1000000)), ((54257/250000),(299849/500000)), ((125103/1000000),(453337/1000000)), ((105021/250000),(220/251)), ((88399/250000),(389399/500000)), ((727931/1000000),1), ((42039/250000),(31657/55000)), ((31007/250000),(22057/50000)), ((37511/50000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(42039/250000)⟩, ⟨1,2,true,(545447/1000000)⟩, ⟨2,0,false,(493651/1000000)⟩, ⟨3,1,false,(266487/500000)⟩, ⟨4,13,true,(37511/50000)⟩, ⟨5,4,true,(5503/10000)⟩, ⟨5,12,false,(22057/50000)⟩, ⟨6,2,false,(433501/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpppmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((125103/1000000),(493651/1000000)), ((31007/250000),(266487/500000)), ((545447/1000000),(433501/500000)), ((212331/500000),(216853/250000)), ((5503/10000),(216853/250000)), ((535519/1000000),(874897/1000000)), ((54257/250000),(277453/500000)), ((31293/250000),(445249/1000000)), ((105021/250000),(387161/500000)), ((13363/31250),(778753/1000000)), ((740781/1000000),1), ((42039/250000),(568017/1000000)), ((31007/250000),(22057/50000)), ((37511/50000),1)]
def cutGroup1 : List Cut := [⟨6,10,true,(740781/1000000)⟩, ⟨7,11,false,(568017/1000000)⟩, ⟨8,7,true,(31293/250000)⟩, ⟨9,9,false,(778753/1000000)⟩, ⟨10,7,false,(445249/1000000)⟩, ⟨11,8,false,(387161/500000)⟩, ⟨12,9,true,(13363/31250)⟩, ⟨13,6,false,(277453/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31293/250000),(493651/1000000)), ((15507/125000),(266487/500000)), ((5503/10000),(433501/500000)), ((212331/500000),(433501/500000)), ((5503/10000),(433501/500000)), ((535519/1000000),(218707/250000)), ((54257/250000),(277453/500000)), ((31293/250000),(445249/1000000)), ((108693/250000),(387161/500000)), ((13363/31250),(778753/1000000)), ((740781/1000000),1), ((42039/250000),(568017/1000000)), ((15507/125000),(22057/50000)), ((37511/50000),1)]
def cutGroup2 : List Cut := [⟨14,8,true,(108693/250000)⟩, ⟨15,2,true,(5503/10000)⟩, ⟨15,4,false,(433501/500000)⟩, ⟨16,0,true,(31293/250000)⟩, ⟨17,5,false,(218707/250000)⟩, ⟨18,12,true,(15507/125000)⟩, ⟨19,1,true,(15507/125000)⟩, ⟨20,3,false,(433501/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31293/250000),(246791/500000)), ((15507/125000),(133141/250000)), ((275723/500000),(433501/500000)), ((106171/250000),(433501/500000)), ((68791/125000),(433501/500000)), ((267893/500000),(218707/250000)), ((54257/250000),(277453/500000)), ((31293/250000),(445249/1000000)), ((108693/250000),(387161/500000)), ((13363/31250),(778753/1000000)), ((740781/1000000),1), ((93557/500000),(568017/1000000)), ((15507/125000),(22057/50000)), ((750733/1000000),1)]
def cutGroup3 : List Cut := [⟨21,3,true,(106171/250000)⟩, ⟨22,5,true,(267893/500000)⟩, ⟨0,11,true,(93557/500000)⟩, ⟨1,2,true,(275723/500000)⟩, ⟨2,0,false,(246791/500000)⟩, ⟨3,1,false,(133141/250000)⟩, ⟨4,13,true,(750733/1000000)⟩, ⟨5,4,true,(68791/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31293/250000),(246791/500000)), ((15507/125000),(133141/250000)), ((275723/500000),(863213/1000000)), ((106171/250000),(433501/500000)), ((68791/125000),(433501/500000)), ((267893/500000),(218707/250000)), ((54257/250000),(277453/500000)), ((152443/1000000),(110411/250000)), ((108693/250000),(387161/500000)), ((13363/31250),(389213/500000)), ((755517/1000000),1), ((93557/500000),(28379/50000)), ((15507/125000),(44073/100000)), ((750733/1000000),1)]
def cutGroup4 : List Cut := [⟨5,12,false,(44073/100000)⟩, ⟨6,2,false,(863213/1000000)⟩, ⟨6,10,true,(755517/1000000)⟩, ⟨7,11,false,(28379/50000)⟩, ⟨8,7,true,(125819/1000000)⟩, ⟨9,9,false,(389213/500000)⟩, ⟨23,7,true,(152443/1000000)⟩, ⟨10,7,false,(110411/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((125819/1000000),(246791/500000)), ((15507/125000),(133141/250000)), ((275723/500000),(863213/1000000)), ((106171/250000),(433501/500000)), ((68791/125000),(863213/1000000)), ((267893/500000),(874181/1000000)), ((6783/31250),(17269/31250)), ((152443/1000000),(110411/250000)), ((1087/2500),(773163/1000000)), ((429119/1000000),(389213/500000)), ((755517/1000000),1), ((93557/500000),(28379/50000)), ((15507/125000),(44073/100000)), ((750733/1000000),1)]
def cutGroup5 : List Cut := [⟨24,6,true,(6783/31250)⟩, ⟨11,8,false,(773163/1000000)⟩, ⟨12,9,true,(429119/1000000)⟩, ⟨13,6,false,(17269/31250)⟩, ⟨14,8,true,(1087/2500)⟩, ⟨15,4,false,(863213/1000000)⟩, ⟨16,0,true,(125819/1000000)⟩, ⟨17,5,false,(874181/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((152443/1000000),(246791/500000)), ((25771/200000),(133141/250000)), ((275723/500000),(863213/1000000)), ((106197/250000),(863213/1000000)), ((68791/125000),(863213/1000000)), ((108419/200000),(874181/1000000)), ((6783/31250),(17269/31250)), ((152443/1000000),(110411/250000)), ((1087/2500),(773163/1000000)), ((429119/1000000),(389213/500000)), ((755517/1000000),1), ((187807/1000000),(28379/50000)), ((124271/1000000),(44073/100000)), ((750733/1000000),1)]
def cutGroup6 : List Cut := [⟨18,12,true,(124271/1000000)⟩, ⟨19,1,true,(124271/1000000)⟩, ⟨25,0,true,(152443/1000000)⟩, ⟨20,3,false,(863213/1000000)⟩, ⟨21,3,true,(106197/250000)⟩, ⟨22,5,true,(108419/200000)⟩, ⟨26,1,true,(25771/200000)⟩, ⟨0,11,true,(187807/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((152443/1000000),(98587/200000)), ((25771/200000),(21151/40000)), ((277591/500000),(431153/500000)), ((106197/250000),(863213/1000000)), ((555127/1000000),(863213/1000000)), ((108419/200000),(874181/1000000)), ((6783/31250),(17269/31250)), ((152443/1000000),(110411/250000)), ((1087/2500),(773163/1000000)), ((429119/1000000),(389213/500000)), ((755517/1000000),1), ((187807/1000000),(28379/50000)), ((25771/200000),(436941/1000000)), ((763713/1000000),1)]
def cutGroup7 : List Cut := [⟨1,2,true,(277591/500000)⟩, ⟨2,0,false,(98587/200000)⟩, ⟨27,12,true,(25771/200000)⟩, ⟨3,1,false,(21151/40000)⟩, ⟨4,13,true,(763713/1000000)⟩, ⟨5,4,true,(555127/1000000)⟩, ⟨5,12,false,(436941/1000000)⟩, ⟨6,2,false,(431153/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((152443/1000000),(98587/200000)), ((25771/200000),(21151/40000)), ((277591/500000),(431153/500000)), ((106197/250000),(863213/1000000)), ((555127/1000000),(863213/1000000)), ((108419/200000),(873359/1000000)), ((44371/200000),(17269/31250)), ((813/5000),(43949/100000)), ((1087/2500),(77001/100000)), ((429119/1000000),(193987/250000)), ((47481/62500),1), ((187807/1000000),(564513/1000000)), ((25771/200000),(436941/1000000)), ((763713/1000000),1)]
def cutGroup8 : List Cut := [⟨6,10,true,(47481/62500)⟩, ⟨7,11,false,(564513/1000000)⟩, ⟨28,5,false,(873359/1000000)⟩, ⟨9,9,false,(193987/250000)⟩, ⟨23,7,true,(813/5000)⟩, ⟨10,7,false,(43949/100000)⟩, ⟨24,6,true,(44371/200000)⟩, ⟨11,8,false,(77001/100000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((152443/1000000),(98587/200000)), ((12903/100000),(21151/40000)), ((277591/500000),(431153/500000)), ((26689/62500),(863213/1000000)), ((555127/1000000),(431153/500000)), ((108419/200000),(873203/1000000)), ((44371/200000),(275213/500000)), ((813/5000),(43949/100000)), ((439599/1000000),(77001/100000)), ((27051/62500),(193987/250000)), ((47481/62500),1), ((187807/1000000),(564513/1000000)), ((12903/100000),(436941/1000000)), ((763713/1000000),1)]
def cutGroup9 : List Cut := [⟨12,9,true,(27051/62500)⟩, ⟨13,6,false,(275213/500000)⟩, ⟨14,8,true,(439599/1000000)⟩, ⟨15,4,false,(431153/500000)⟩, ⟨29,3,true,(26689/62500)⟩, ⟨17,5,false,(873203/1000000)⟩, ⟨18,12,true,(12903/100000)⟩, ⟨19,1,true,(12903/100000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨25,0,true,(813/5000)⟩, ⟨20,3,false,(431153/500000)⟩, ⟨21,3,true,(42711/100000)⟩, ⟨22,5,true,(545027/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRpppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state71, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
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
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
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
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  exact coordinate_bounds p hbox hs hstate71


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (7,0,8) true, Bracket.fact (1,6,8) true, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-164852758651/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-99002649/8000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((4626245211/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-18874191209/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((22219801821/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((1544649233/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-94636561/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,5,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-20316208679/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,1,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-70272674261/500000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-1247351789/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((19104031129/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (6,8,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,0,8) true) :: (Bracket.fact (1,6,8) true) :: tb11
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .hull 5, .central true, .hull 4, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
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
  have hf19 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb20 := (Bracket.fact (2,5,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 5) (V 1) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (4,5,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (2,5,6) true
    change 0 < sarea (W 2) (W 5) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (2,5,6) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨158, false, (19075148733/25000000000)⟩, ⟨139, false, (126094118029/200000000000)⟩, ⟨138, false, (69/100)⟩, ⟨356, false, (640451/1000000)⟩, ⟨135, false, (431153/500000)⟩, ⟨134, false, (433576590873/500000000000)⟩, ⟨128, false, (8333727293/10000000000)⟩, ⟨259, false, (183319/250000)⟩, ⟨249, false, (87097/100000)⟩, ⟨124, false, (87179696009/100000000000)⟩, ⟨245, false, (68897971033/100000000000)⟩, ⟨239, false, (183319/250000)⟩, ⟨123, false, (160074700757/250000000000)⟩, ⟨235, false, (183319/250000)⟩, ⟨58, false, (823406913711/1000000000000)⟩, ⟨15, false, (306378615259/500000000000)⟩, ⟨14, false, (710603/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (793141651/1000000000)⟩, ⟨38, false, (138664284717/250000000000)⟩, ⟨13, false, (306378615259/500000000000)⟩, ⟨35, false, (431153/500000)⟩, ⟨34, false, (405722914763/500000000000)⟩, ⟨28, false, (10615673139/20000000000)⟩, ⟨27, false, (21168603137/40000000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (132846218919/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (111026794767/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221673231699/500000000000)⟩, ⟨345, true, (68847/500000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (361264369619/1000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (144798719511/500000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (15472559541/50000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (19075148733/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((19075148733/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (126094118029/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((126094118029/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,6) true (640451/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((640451/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (431153/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((431153/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (433576590873/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((433576590873/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (8333727293/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((8333727293/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (183319/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((183319/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (87097/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((87097/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (87179696009/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((87179696009/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (68897971033/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((68897971033/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (183319/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((183319/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (160074700757/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((160074700757/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (183319/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((183319/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (823406913711/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((823406913711/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (306378615259/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((306378615259/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (710603/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((710603/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (793141651/1000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((793141651/1000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (138664284717/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((138664284717/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (306378615259/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((306378615259/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (431153/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((431153/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (405722914763/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((405722914763/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (10615673139/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((10615673139/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (21168603137/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((21168603137/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (132846218919/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-132846218919/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (111026794767/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-111026794767/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (221673231699/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-221673231699/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (68847/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-68847/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (361264369619/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-361264369619/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (144798719511/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-144798719511/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (15472559541/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-15472559541/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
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
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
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
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,3,4,1⟩
def clause : Clause := [[(-1,[38, 148]), (1,[48, 138]), (-1,[18, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 3 2 4 1 8
def clause : Clause := [[(-1,[124, 38]), (-1,[148, 23]), (1,[128, 34]), (-1,[248, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 1 2 4 7 9
def clause : Clause := [[(-1,[247, 19]), (-1,[479, 12]), (-1,[279, 14]), (1,[249, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 7 2 4 1 8
def clause : Clause := [[(1,[124, 78]), (-1,[148, 27]), (-1,[128, 47]), (-1,[248, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 2 3 6 7
def clause : Clause := [[(-1,[236, 78]), (1,[367, 28]), (-1,[267, 38]), (-1,[237, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 8 2 4 1 9
def clause : Clause := [[(1,[124, 89]), (-1,[149, 28]), (-1,[129, 48]), (-1,[249, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 8 2 6 7 9
def clause : Clause := [[(-1,[267, 89]), (1,[679, 28]), (-1,[279, 68]), (-1,[269, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 1 7 0 3 5 8
def clause : Clause := [[(-1,[35, 178]), (-1,[358, 17]), (1,[58, 137]), (-1,[38, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(1,[35, 167]), (-1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.supportPent (3,8,4,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 0 3 2 5 6 8
def clause : Clause := [[(-1,[256, 38]), (-1,[568, 23]), (1,[268, 35]), (-1,[258, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(1,[134, 78]), (-1,[148, 37]), (-1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨3,0,2,5,7⟩
def clause : Clause := [[(-1,[23, 357]), (1,[35, 237]), (-1,[37, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 6 8 2 4 1 9
def clause : Clause := [[(1,[124, 689]), (-1,[149, 268]), (-1,[129, 468]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 4 1 0 2 8 9
def clause : Clause := [[(-1,[28, 149]), (-1,[289, 14]), (1,[89, 124]), (-1,[29, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 2 9 4 5 1 6
def clause : Clause := [[(-1,[145, 269]), (1,[156, 249]), (-1,[146, 259]), (-1,[456, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,7,0) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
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
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C47.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 9) (W 2) (W 4) at hS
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
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [76, 66, 74, 70, 19], ⟨56, true, (4123/25000)⟩⟩, ⟨.polynomial 1, [65, 60, 63, 61, 7], ⟨234, true, (108581/1000000)⟩⟩, ⟨.polynomial 2, [63, 51, 60, 58, 9], ⟨246, true, (123403/1000000)⟩⟩, ⟨.polynomial 3, [79, 48, 76, 50, 25], ⟨358, true, (63441/500000)⟩⟩, ⟨.polynomial 4, [79, 0, 77, 48, 25], ⟨138, true, (110333/500000)⟩⟩, ⟨.polynomial 5, [88, 41, 76, 65, 21], ⟨247, true, (127341/1000000)⟩⟩, ⟨.polynomial 6, [4, 41, 66, 51, 11], ⟨248, true, (27341/250000)⟩⟩, ⟨.polynomial 7, [83, 37, 6, 50, 10], ⟨57, true, (124723/1000000)⟩⟩]
def state0 : List Endpoint := [⟨57, true, (124723/1000000)⟩, ⟨248, true, (27341/250000)⟩, ⟨247, true, (127341/1000000)⟩, ⟨138, true, (110333/500000)⟩, ⟨358, true, (63441/500000)⟩, ⟨246, true, (123403/1000000)⟩, ⟨234, true, (108581/1000000)⟩, ⟨56, true, (4123/25000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [65, 51, 63, 52, 21], ⟨157, true, (4649/40000)⟩⟩, ⟨.polynomial 9, [90, 43, 77, 69, 25], ⟨129, true, (51499/500000)⟩⟩, ⟨.polynomial 10, [85, 45, 82, 5, 15], ⟨18, true, (160763/1000000)⟩⟩, ⟨.polynomial 11, [86, 42, 79, 55, 12], ⟨15, true, (61521/500000)⟩⟩, ⟨.polynomial 11, [87, 43, 80, 56, 27], ⟨139, true, (126599/1000000)⟩⟩, ⟨.polynomial 12, [86, 48, 2, 58, 15], ⟨48, true, (134481/1000000)⟩⟩, ⟨.polynomial 13, [72, 45, 4, 51, 21], ⟨149, true, (101081/1000000)⟩⟩, ⟨.polynomial 14, [75, 88, 50, 99, 8, 90, 37], ⟨128, true, (308197/1000000)⟩⟩]
def state1 : List Endpoint := [⟨128, true, (308197/1000000)⟩, ⟨149, true, (101081/1000000)⟩, ⟨48, true, (134481/1000000)⟩, ⟨139, true, (126599/1000000)⟩, ⟨15, true, (61521/500000)⟩, ⟨18, true, (160763/1000000)⟩, ⟨129, true, (51499/500000)⟩, ⟨157, true, (4649/40000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [81, 87, 59, 99, 71, 93, 33], ⟨237, true, (116917/1000000)⟩⟩, ⟨.polynomial 16, [11, 85, 49, 98, 65, 89, 25], ⟨17, true, (1129/10000)⟩⟩, ⟨.polynomial 17, [78, 84, 53, 98, 11, 87, 24], ⟨46, true, (60393/500000)⟩⟩, ⟨.polynomial 18, [54, 98, 3, 90, 12, 1, 28], ⟨78, true, (17041/125000)⟩⟩, ⟨.polynomial 19, [83, 0, 71, 93, 3, 86, 43], ⟨367, true, (11657/125000)⟩⟩, ⟨.polynomial 20, [6, 99, 11, 7, 79, 10, 30], ⟨89, true, (176213/1000000)⟩⟩, ⟨.polynomial 21, [73, 0, 70, 88, 71, 2, 45], ⟨679, true, (20729/200000)⟩⟩, ⟨.polynomial 22, [65, 81, 50, 21, 10, 20, 32], ⟨369, true, (6471/62500)⟩⟩]
def state2 : List Endpoint := [⟨369, true, (6471/62500)⟩, ⟨679, true, (20729/200000)⟩, ⟨89, true, (176213/1000000)⟩, ⟨367, true, (11657/125000)⟩, ⟨78, true, (17041/125000)⟩, ⟨46, true, (60393/500000)⟩, ⟨17, true, (1129/10000)⟩, ⟨237, true, (116917/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [98, 78, 90, 89, 97, 80, 49], ⟨368, true, (112813/1000000)⟩⟩, ⟨.polynomial 24, [97, 80, 61, 107, 96, 82, 35], ⟨17, true, (31021/250000)⟩⟩, ⟨.polynomial 25, [82, 13, 75, 70, 79, 68, 38], ⟨569, true, (139541/1000000)⟩⟩, ⟨.polynomial 26, [103, 60, 23, 98, 100, 66, 41], ⟨347, true, (62113/500000)⟩⟩, ⟨.polynomial 27, [104, 54, 24, 2, 101, 19, 42], ⟨137, true, (27377/200000)⟩⟩, ⟨.polynomial 28, [73, 96, 17, 8, 104, 59, 50], ⟨167, true, (25817/250000)⟩⟩, ⟨.polynomial 29, [74, 96, 18, 5, 105, 59, 51], ⟨168, true, (166239/1000000)⟩⟩, ⟨.polynomial 30, [111, 12, 28], ⟨24, true, (337189/1000000)⟩⟩]
def state3 : List Endpoint := [⟨24, true, (337189/1000000)⟩, ⟨168, true, (166239/1000000)⟩, ⟨167, true, (25817/250000)⟩, ⟨137, true, (27377/200000)⟩, ⟨347, true, (62113/500000)⟩, ⟨569, true, (139541/1000000)⟩, ⟨17, true, (31021/250000)⟩, ⟨368, true, (112813/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [53, 24, 75], ⟨37, false, (644583/1000000)⟩⟩, ⟨.polynomial 32, [107, 99, 8], ⟨38, true, (298813/1000000)⟩⟩, ⟨.polynomial 33, [105, 8, 70], ⟨14, true, (77521/250000)⟩⟩, ⟨.polynomial 34, [27, 15, 63], ⟨58, true, (354051/1000000)⟩⟩, ⟨.polynomial 35, [19, 91, 79], ⟨235, true, (302917/1000000)⟩⟩, ⟨.polynomial 36, [31, 92, 76], ⟨245, true, (313341/1000000)⟩⟩, ⟨.polynomial 37, [94, 87, 11], ⟨259, true, (325541/1000000)⟩⟩, ⟨.polynomial 38, [91, 90, 9], ⟨127, true, (72317/250000)⟩⟩]
def state4 : List Endpoint := [⟨127, true, (72317/250000)⟩, ⟨259, true, (325541/1000000)⟩, ⟨245, true, (313341/1000000)⟩, ⟨235, true, (302917/1000000)⟩, ⟨58, true, (354051/1000000)⟩, ⟨14, true, (77521/250000)⟩, ⟨38, true, (298813/1000000)⟩, ⟨37, false, (644583/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [92, 90, 9], ⟨128, true, (352239/1000000)⟩⟩, ⟨.polynomial 40, [92, 90, 18], ⟨279, true, (57929/200000)⟩⟩, ⟨.polynomial 41, [85, 21, 72], ⟨356, true, (34907/125000)⟩⟩, ⟨.polynomial 42, [34, 71, 69], ⟨158, true, (12089/40000)⟩⟩, ⟨.polynomial 43, [10, 11], ⟨378, true, (110533/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [69, 96, 112, 125, 11, 107, 0], ⟨368, true, (132249/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [69, 96, 112, 126, 11, 106, 81], ⟨146, true, (357159/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [70, 97, 113, 127, 118, 41, 80], ⟨467, true, (12377/125000)⟩⟩]
def state5 : List Endpoint := [⟨467, true, (12377/125000)⟩, ⟨146, true, (357159/1000000)⟩, ⟨368, true, (132249/1000000)⟩, ⟨378, true, (110533/1000000)⟩, ⟨158, true, (12089/40000)⟩, ⟨356, true, (34907/125000)⟩, ⟨279, true, (57929/200000)⟩, ⟨128, true, (352239/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨467, true, (12377/125000)⟩, ⟨146, true, (357159/1000000)⟩, ⟨368, true, (132249/1000000)⟩, ⟨158, true, (12089/40000)⟩, ⟨356, true, (34907/125000)⟩, ⟨279, true, (57929/200000)⟩, ⟨128, true, (352239/1000000)⟩, ⟨127, true, (72317/250000)⟩, ⟨259, true, (325541/1000000)⟩, ⟨245, true, (313341/1000000)⟩, ⟨235, true, (302917/1000000)⟩, ⟨58, true, (354051/1000000)⟩, ⟨14, true, (77521/250000)⟩, ⟨38, true, (298813/1000000)⟩, ⟨24, true, (337189/1000000)⟩, ⟨137, true, (27377/200000)⟩, ⟨347, true, (62113/500000)⟩, ⟨17, true, (31021/250000)⟩, ⟨369, true, (6471/62500)⟩, ⟨367, true, (11657/125000)⟩, ⟨78, true, (17041/125000)⟩, ⟨46, true, (60393/500000)⟩, ⟨149, true, (101081/1000000)⟩, ⟨48, true, (134481/1000000)⟩, ⟨139, true, (126599/1000000)⟩, ⟨15, true, (61521/500000)⟩, ⟨129, true, (51499/500000)⟩, ⟨157, true, (4649/40000)⟩, ⟨57, true, (124723/1000000)⟩, ⟨248, true, (27341/250000)⟩, ⟨138, true, (110333/500000)⟩, ⟨358, true, (63441/500000)⟩, ⟨246, true, (123403/1000000)⟩, ⟨234, true, (108581/1000000)⟩, ⟨56, true, (4123/25000)⟩, ⟨158, false, (19075148733/25000000000)⟩, ⟨139, false, (126094118029/200000000000)⟩, ⟨135, false, (431153/500000)⟩, ⟨134, false, (433576590873/500000000000)⟩, ⟨128, false, (8333727293/10000000000)⟩, ⟨259, false, (183319/250000)⟩, ⟨249, false, (87097/100000)⟩, ⟨124, false, (87179696009/100000000000)⟩, ⟨239, false, (183319/250000)⟩, ⟨123, false, (160074700757/250000000000)⟩, ⟨235, false, (183319/250000)⟩, ⟨58, false, (823406913711/1000000000000)⟩, ⟨15, false, (306378615259/500000000000)⟩, ⟨14, false, (710603/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (793141651/1000000000)⟩, ⟨38, false, (138664284717/250000000000)⟩, ⟨13, false, (306378615259/500000000000)⟩, ⟨35, false, (431153/500000)⟩, ⟨34, false, (405722914763/500000000000)⟩, ⟨28, false, (10615673139/20000000000)⟩, ⟨27, false, (21168603137/40000000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (132846218919/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (111026794767/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221673231699/500000000000)⟩, ⟨345, true, (68847/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19, 20, 22, 24, 27, 28, 29, 33, 34, 35, 36, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 103, 104, 106, 108, 110, 111, 112, 114, 116, 117, 119, 122, 123, 124, 126, 128, 129, 132] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [55, 78, 88, 96, 17, 7, 58], ⟨167, true, (66417/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [54, 5, 35, 93, 90, 25, 63], ⟨169, true, (3977/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [54, 73, 92, 94, 25, 76, 66], ⟨468, true, (5101/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [54, 5, 91, 95, 97, 14], ⟨56, true, (175727/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [55, 6, 92, 96, 57, 35], ⟨356, false, (68983/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [56, 7, 93, 97, 30, 78, 8], ⟨156, true, (45107/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [55, 74, 34, 97, 94, 3, 66], ⟨678, true, (12431/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [55, 72, 24, 98, 21, 91], ⟨247, true, (33739/250000)⟩⟩]
def state6 : List Endpoint := [⟨247, true, (33739/250000)⟩, ⟨678, true, (12431/100000)⟩, ⟨156, true, (45107/200000)⟩, ⟨356, false, (68983/125000)⟩, ⟨56, true, (175727/1000000)⟩, ⟨468, true, (5101/40000)⟩, ⟨169, true, (3977/40000)⟩, ⟨167, true, (66417/500000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [56, 73, 25, 99, 105, 50], ⟨127, false, (315717/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [57, 74, 26, 100, 104, 38, 15], ⟨278, true, (163351/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [58, 75, 27, 101, 23, 84, 40], ⟨378, true, (136643/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [57, 70, 31, 39, 109, 21, 96], ⟨237, true, (25551/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [57, 84, 93, 0, 38, 36, 74], ⟨179, true, (98529/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [57, 84, 93, 99, 18, 83, 0], ⟨679, true, (30591/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [57, 32, 91, 100, 111, 107, 103], ⟨16, true, (11659/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [57, 16, 95, 47, 23, 81, 77], ⟨569, true, (188267/1000000)⟩⟩]
def state7 : List Endpoint := [⟨569, true, (188267/1000000)⟩, ⟨16, true, (11659/100000)⟩, ⟨679, true, (30591/250000)⟩, ⟨179, true, (98529/1000000)⟩, ⟨237, true, (25551/200000)⟩, ⟨378, true, (136643/1000000)⟩, ⟨278, true, (163351/1000000)⟩, ⟨127, false, (315717/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [57, 79, 21, 8, 113, 28, 105], ⟨17, true, (20649/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [57, 1, 94, 99, 26, 100], ⟨246, true, (127759/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [9, 17, 97, 98, 51, 93, 34], ⟨346, true, (16019/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [56, 46, 34, 91, 93, 86, 83], ⟨478, true, (5653/50000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [15, 81, 39, 92, 93, 14], ⟨157, true, (65779/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [16, 82, 40, 93, 45, 83, 19], ⟨179, true, (3117/31250)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [57, 80, 81, 1, 116, 115, 35], ⟨37, true, (332999/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [58, 81, 82, 2, 19, 8, 111], ⟨67, true, (52979/500000)⟩⟩]
def state8 : List Endpoint := [⟨67, true, (52979/500000)⟩, ⟨37, true, (332999/1000000)⟩, ⟨179, true, (3117/31250)⟩, ⟨157, true, (65779/500000)⟩, ⟨478, true, (5653/50000)⟩, ⟨346, true, (16019/100000)⟩, ⟨246, true, (127759/1000000)⟩, ⟨17, true, (20649/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨67, true, (52979/500000)⟩, ⟨37, true, (332999/1000000)⟩, ⟨179, true, (3117/31250)⟩, ⟨157, true, (65779/500000)⟩, ⟨478, true, (5653/50000)⟩, ⟨346, true, (16019/100000)⟩, ⟨246, true, (127759/1000000)⟩, ⟨17, true, (20649/125000)⟩, ⟨569, true, (188267/1000000)⟩, ⟨16, true, (11659/100000)⟩, ⟨679, true, (30591/250000)⟩, ⟨378, true, (136643/1000000)⟩, ⟨278, true, (163351/1000000)⟩, ⟨127, false, (315717/500000)⟩, ⟨247, true, (33739/250000)⟩, ⟨678, true, (12431/100000)⟩, ⟨356, false, (68983/125000)⟩, ⟨167, true, (66417/500000)⟩, ⟨467, true, (12377/125000)⟩, ⟨368, true, (132249/1000000)⟩, ⟨356, true, (34907/125000)⟩, ⟨235, true, (302917/1000000)⟩, ⟨46, true, (60393/500000)⟩, ⟨149, true, (101081/1000000)⟩, ⟨248, true, (27341/250000)⟩, ⟨158, false, (19075148733/25000000000)⟩, ⟨139, false, (126094118029/200000000000)⟩, ⟨135, false, (431153/500000)⟩, ⟨134, false, (433576590873/500000000000)⟩, ⟨128, false, (8333727293/10000000000)⟩, ⟨259, false, (183319/250000)⟩, ⟨249, false, (87097/100000)⟩, ⟨124, false, (87179696009/100000000000)⟩, ⟨123, false, (160074700757/250000000000)⟩, ⟨58, false, (823406913711/1000000000000)⟩, ⟨15, false, (306378615259/500000000000)⟩, ⟨14, false, (710603/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (793141651/1000000000)⟩, ⟨38, false, (138664284717/250000000000)⟩, ⟨13, false, (306378615259/500000000000)⟩, ⟨35, false, (431153/500000)⟩, ⟨34, false, (405722914763/500000000000)⟩, ⟨28, false, (10615673139/20000000000)⟩, ⟨27, false, (21168603137/40000000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (132846218919/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (111026794767/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221673231699/500000000000)⟩, ⟨345, true, (68847/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 19, 23, 24, 26, 28, 34, 45, 46, 53, 59, 60, 61, 62, 63, 64, 65, 66, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 109, 110, 111, 112, 113, 115, 116, 118, 120, 121, 122] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [25, 46, 47, 3, 21, 70, 68], ⟨237, true, (17657/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [26, 47, 48, 4, 21, 58, 20], ⟨367, true, (122469/1000000)⟩⟩, ⟨.polynomial 44, [77, 41], ⟨58, true, (395717/1000000)⟩⟩, ⟨.polynomial 45, [3, 51], ⟨35, true, (44113/62500)⟩⟩, ⟨.polynomial 46, [68, 22], ⟨124, true, (349433/500000)⟩⟩, ⟨.polynomial 47, [69, 23], ⟨249, true, (349433/500000)⟩⟩, ⟨.polynomial 48, [82, 28, 12], ⟨24, true, (68309/200000)⟩⟩, ⟨.polynomial 49, [81, 29, 12], ⟨34, true, (46747/125000)⟩⟩]
def state9 : List Endpoint := [⟨34, true, (46747/125000)⟩, ⟨24, true, (68309/200000)⟩, ⟨249, true, (349433/500000)⟩, ⟨124, true, (349433/500000)⟩, ⟨35, true, (44113/62500)⟩, ⟨58, true, (395717/1000000)⟩, ⟨367, true, (122469/1000000)⟩, ⟨237, true, (17657/125000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [82, 17, 65], ⟨13, true, (30259/100000)⟩⟩, ⟨.polynomial 51, [83, 80, 28], ⟨38, true, (318249/1000000)⟩⟩, ⟨.polynomial 52, [83, 17, 61], ⟨14, true, (43899/125000)⟩⟩, ⟨.polynomial 53, [10, 77, 69], ⟨235, true, (40907/125000)⟩⟩, ⟨.polynomial 54, [26, 78, 66], ⟨245, true, (80239/250000)⟩⟩, ⟨.polynomial 55, [79, 25, 60], ⟨258, true, (349351/1000000)⟩⟩, ⟨.polynomial 56, [81, 77, 22], ⟨259, true, (374267/1000000)⟩⟩, ⟨.polynomial 57, [80, 79, 32], ⟨127, true, (159417/500000)⟩⟩]
def state10 : List Endpoint := [⟨127, true, (159417/500000)⟩, ⟨259, true, (374267/1000000)⟩, ⟨258, true, (349351/1000000)⟩, ⟨245, true, (80239/250000)⟩, ⟨235, true, (40907/125000)⟩, ⟨14, true, (43899/125000)⟩, ⟨38, true, (318249/1000000)⟩, ⟨13, true, (30259/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 58, [80, 79, 26], ⟨279, true, (77091/250000)⟩⟩, ⟨.polynomial 59, [75, 15, 65], ⟨356, true, (308469/1000000)⟩⟩, ⟨.polynomial 60, [69, 22, 64], ⟨148, true, (14953/50000)⟩⟩, ⟨.polynomial 61, [22, 66, 65], ⟨158, true, (158779/500000)⟩⟩, ⟨.polynomial 62, [68, 67, 35], ⟨568, true, (31031/100000)⟩⟩, ⟨.polynomial 0, [17, 92, 95, 18, 60], ⟨56, true, (184693/1000000)⟩⟩, ⟨.polynomial 1, [92, 46, 90, 17, 51], ⟨234, true, (114603/1000000)⟩⟩, ⟨.polynomial 2, [10, 86, 17, 90, 53], ⟨246, true, (64671/500000)⟩⟩]
def state11 : List Endpoint := [⟨246, true, (64671/500000)⟩, ⟨234, true, (114603/1000000)⟩, ⟨56, true, (184693/1000000)⟩, ⟨568, true, (31031/100000)⟩, ⟨158, true, (158779/500000)⟩, ⟨148, true, (14953/50000)⟩, ⟨356, true, (308469/1000000)⟩, ⟨279, true, (77091/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 3, [20, 84, 14, 86, 66], ⟨358, true, (8431/62500)⟩⟩, ⟨.polynomial 4, [16, 0, 15, 84, 66], ⟨138, true, (252217/1000000)⟩⟩, ⟨.polynomial 5, [19, 77, 99, 21, 62], ⟨247, true, (136163/1000000)⟩⟩, ⟨.polynomial 63, [19, 8, 16, 87, 55], ⟨48, true, (166639/1000000)⟩⟩, ⟨.polynomial 6, [5, 9, 23, 88, 56], ⟨248, true, (4579/40000)⟩⟩, ⟨.polynomial 7, [25, 77, 7, 87, 45], ⟨57, true, (150067/1000000)⟩⟩, ⟨.polynomial 9, [107, 53, 102, 25, 66], ⟨129, true, (26173/250000)⟩⟩, ⟨.polynomial 11, [22, 80, 103, 90, 57], ⟨15, true, (126521/1000000)⟩⟩]
def state12 : List Endpoint := [⟨15, true, (126521/1000000)⟩, ⟨129, true, (26173/250000)⟩, ⟨57, true, (150067/1000000)⟩, ⟨248, true, (4579/40000)⟩, ⟨48, true, (166639/1000000)⟩, ⟨247, true, (136163/1000000)⟩, ⟨138, true, (252217/1000000)⟩, ⟨358, true, (8431/62500)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 11, [23, 81, 104, 91, 67], ⟨139, true, (130179/1000000)⟩⟩, ⟨.polynomial 13, [27, 82, 2, 85, 63], ⟨149, true, (101913/1000000)⟩⟩, ⟨.polynomial 64, [101, 24, 13, 112, 20, 108, 75], ⟨268, true, (105467/1000000)⟩⟩, ⟨.polynomial 17, [30, 106, 16, 111, 6, 44, 64], ⟨46, true, (63689/500000)⟩⟩, ⟨.polynomial 65, [17, 37, 10, 109, 96, 43, 64], ⟨78, true, (159609/1000000)⟩⟩, ⟨.polynomial 23, [111, 23, 108, 25, 27, 104, 82], ⟨368, true, (134089/1000000)⟩⟩, ⟨.polynomial 26, [34, 42, 13, 111, 28, 92, 72], ⟨347, true, (148093/1000000)⟩⟩, ⟨.polynomial 27, [35, 85, 14, 46, 29, 42, 73], ⟨137, true, (39407/250000)⟩⟩]
def state13 : List Endpoint := [⟨137, true, (39407/250000)⟩, ⟨347, true, (148093/1000000)⟩, ⟨368, true, (134089/1000000)⟩, ⟨78, true, (159609/1000000)⟩, ⟨46, true, (63689/500000)⟩, ⟨268, true, (105467/1000000)⟩, ⟨149, true, (101913/1000000)⟩, ⟨139, true, (130179/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 29, [99, 111, 8, 2, 31, 19, 81], ⟨168, true, (37687/200000)⟩⟩, ⟨.polynomial 30, [117, 5, 17], ⟨24, true, (8743/25000)⟩⟩, ⟨.polynomial 66, [118, 113, 7], ⟨28, true, (291467/1000000)⟩⟩, ⟨.polynomial 32, [117, 114, 5], ⟨38, true, (320089/1000000)⟩⟩, ⟨.polynomial 34, [14, 7, 91], ⟨58, true, (100669/250000)⟩⟩, ⟨.polynomial 36, [18, 111, 99], ⟨245, true, (322163/1000000)⟩⟩, ⟨.polynomial 39, [111, 11, 5], ⟨128, true, (193451/500000)⟩⟩, ⟨.polynomial 67, [32, 92], ⟨59, true, (30457/250000)⟩⟩]
def state14 : List Endpoint := [⟨59, true, (30457/250000)⟩, ⟨128, true, (193451/500000)⟩, ⟨245, true, (322163/1000000)⟩, ⟨58, true, (100669/250000)⟩, ⟨38, true, (320089/1000000)⟩, ⟨28, true, (291467/1000000)⟩, ⟨24, true, (8743/25000)⟩, ⟨168, true, (37687/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨59, true, (30457/250000)⟩, ⟨128, true, (193451/500000)⟩, ⟨245, true, (322163/1000000)⟩, ⟨58, true, (100669/250000)⟩, ⟨38, true, (320089/1000000)⟩, ⟨28, true, (291467/1000000)⟩, ⟨24, true, (8743/25000)⟩, ⟨137, true, (39407/250000)⟩, ⟨347, true, (148093/1000000)⟩, ⟨78, true, (159609/1000000)⟩, ⟨268, true, (105467/1000000)⟩, ⟨149, true, (101913/1000000)⟩, ⟨139, true, (130179/1000000)⟩, ⟨15, true, (126521/1000000)⟩, ⟨57, true, (150067/1000000)⟩, ⟨248, true, (4579/40000)⟩, ⟨48, true, (166639/1000000)⟩, ⟨138, true, (252217/1000000)⟩, ⟨358, true, (8431/62500)⟩, ⟨246, true, (64671/500000)⟩, ⟨234, true, (114603/1000000)⟩, ⟨56, true, (184693/1000000)⟩, ⟨568, true, (31031/100000)⟩, ⟨158, true, (158779/500000)⟩, ⟨148, true, (14953/50000)⟩, ⟨356, true, (308469/1000000)⟩, ⟨279, true, (77091/250000)⟩, ⟨127, true, (159417/500000)⟩, ⟨259, true, (374267/1000000)⟩, ⟨235, true, (40907/125000)⟩, ⟨14, true, (43899/125000)⟩, ⟨13, true, (30259/100000)⟩, ⟨249, true, (349433/500000)⟩, ⟨124, true, (349433/500000)⟩, ⟨35, true, (44113/62500)⟩, ⟨367, true, (122469/1000000)⟩, ⟨67, true, (52979/500000)⟩, ⟨179, true, (3117/31250)⟩, ⟨157, true, (65779/500000)⟩, ⟨478, true, (5653/50000)⟩, ⟨17, true, (20649/125000)⟩, ⟨16, true, (11659/100000)⟩, ⟨378, true, (136643/1000000)⟩, ⟨127, false, (315717/500000)⟩, ⟨158, false, (19075148733/25000000000)⟩, ⟨135, false, (431153/500000)⟩, ⟨134, false, (433576590873/500000000000)⟩, ⟨128, false, (8333727293/10000000000)⟩, ⟨259, false, (183319/250000)⟩, ⟨249, false, (87097/100000)⟩, ⟨124, false, (87179696009/100000000000)⟩, ⟨123, false, (160074700757/250000000000)⟩, ⟨58, false, (823406913711/1000000000000)⟩, ⟨14, false, (710603/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (793141651/1000000000)⟩, ⟨38, false, (138664284717/250000000000)⟩, ⟨13, false, (306378615259/500000000000)⟩, ⟨35, false, (431153/500000)⟩, ⟨34, false, (405722914763/500000000000)⟩, ⟨28, false, (10615673139/20000000000)⟩, ⟨27, false, (21168603137/40000000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (132846218919/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (111026794767/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (221673231699/500000000000)⟩, ⟨345, true, (68847/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 36, 37, 39, 42, 43, 44, 46, 48, 50, 51, 52, 55, 57, 59, 61, 73, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [61, 81, 36, 92, 4, 85, 42], ⟨368, true, (4393/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [61, 11, 89, 93, 31, 34, 25], ⟨146, true, (379469/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [62, 12, 90, 94, 42, 29, 65], ⟨167, true, (146913/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [61, 28, 24, 94, 92, 15, 69], ⟨169, true, (100963/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [61, 78, 45, 95, 20, 81, 28], ⟨468, true, (2709/20000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [61, 4, 93, 96, 39, 8], ⟨56, true, (9293/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [62, 5, 94, 97, 64, 24], ⟨356, false, (550521/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [63, 6, 95, 98, 97, 15, 46], ⟨467, true, (66/625)⟩⟩]
def state15 : List Endpoint := [⟨467, true, (66/625)⟩, ⟨356, false, (550521/1000000)⟩, ⟨56, true, (9293/50000)⟩, ⟨468, true, (2709/20000)⟩, ⟨169, true, (100963/1000000)⟩, ⟨167, true, (146913/1000000)⟩, ⟨146, true, (379469/1000000)⟩, ⟨368, true, (4393/31250)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [64, 7, 96, 99, 21, 84, 31], ⟨156, true, (115209/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [63, 80, 23, 99, 97, 4, 31], ⟨678, true, (131521/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [63, 78, 50, 100, 16, 43], ⟨247, true, (137233/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [64, 79, 51, 101, 16, 26, 12], ⟨278, true, (43323/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [65, 80, 52, 102, 16, 89, 29], ⟨378, true, (143557/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [64, 87, 95, 99, 39, 86, 50], ⟨679, true, (6263/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [64, 12, 96, 33, 46, 25], ⟨469, true, (319317/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [65, 13, 97, 34, 43, 84, 81], ⟨569, true, (215427/1000000)⟩⟩]
def state16 : List Endpoint := [⟨569, true, (215427/1000000)⟩, ⟨469, true, (319317/1000000)⟩, ⟨679, true, (6263/50000)⟩, ⟨378, true, (143557/1000000)⟩, ⟨278, true, (43323/250000)⟩, ⟨247, true, (137233/1000000)⟩, ⟨678, true, (131521/1000000)⟩, ⟨156, true, (115209/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [65, 1, 96, 35, 109, 46, 105], ⟨16, true, (120569/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [66, 84, 43, 6, 110, 47, 106], ⟨17, true, (46103/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [66, 2, 98, 102, 20, 50], ⟨246, true, (25899/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [67, 3, 99, 103, 69, 91, 30], ⟨146, false, (620887/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [63, 17, 101, 102, 40, 98, 28], ⟨346, true, (83977/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [64, 18, 102, 103, 36, 45, 60], ⟨468, true, (8799/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [67, 60, 29, 97, 99, 92, 46], ⟨478, true, (115223/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [16, 88, 58, 98, 57, 17], ⟨57, true, (15063/100000)⟩⟩]
def state17 : List Endpoint := [⟨57, true, (15063/100000)⟩, ⟨478, true, (115223/1000000)⟩, ⟨468, true, (8799/62500)⟩, ⟨346, true, (83977/500000)⟩, ⟨146, false, (620887/1000000)⟩, ⟨246, true, (25899/200000)⟩, ⟨17, true, (46103/250000)⟩, ⟨16, true, (120569/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨57, true, (15063/100000)⟩, ⟨478, true, (115223/1000000)⟩, ⟨468, true, (8799/62500)⟩, ⟨346, true, (83977/500000)⟩, ⟨146, false, (620887/1000000)⟩, ⟨246, true, (25899/200000)⟩, ⟨17, true, (46103/250000)⟩, ⟨16, true, (120569/1000000)⟩, ⟨569, true, (215427/1000000)⟩, ⟨679, true, (6263/50000)⟩, ⟨378, true, (143557/1000000)⟩, ⟨278, true, (43323/250000)⟩, ⟨678, true, (131521/1000000)⟩, ⟨156, true, (115209/500000)⟩, ⟨467, true, (66/625)⟩, ⟨356, false, (550521/1000000)⟩, ⟨56, true, (9293/50000)⟩, ⟨169, true, (100963/1000000)⟩, ⟨167, true, (146913/1000000)⟩, ⟨368, true, (4393/31250)⟩, ⟨59, true, (30457/250000)⟩, ⟨38, true, (320089/1000000)⟩, ⟨78, true, (159609/1000000)⟩, ⟨149, true, (101913/1000000)⟩, ⟨139, true, (130179/1000000)⟩, ⟨248, true, (4579/40000)⟩, ⟨356, true, (308469/1000000)⟩, ⟨235, true, (40907/125000)⟩, ⟨13, true, (30259/100000)⟩, ⟨124, true, (349433/500000)⟩, ⟨35, true, (44113/62500)⟩, ⟨367, true, (122469/1000000)⟩, ⟨127, false, (315717/500000)⟩, ⟨158, false, (19075148733/25000000000)⟩, ⟨135, false, (431153/500000)⟩, ⟨134, false, (433576590873/500000000000)⟩, ⟨128, false, (8333727293/10000000000)⟩, ⟨259, false, (183319/250000)⟩, ⟨249, false, (87097/100000)⟩, ⟨124, false, (87179696009/100000000000)⟩, ⟨123, false, (160074700757/250000000000)⟩, ⟨58, false, (823406913711/1000000000000)⟩, ⟨14, false, (710603/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (793141651/1000000000)⟩, ⟨38, false, (138664284717/250000000000)⟩, ⟨35, false, (431153/500000)⟩, ⟨34, false, (405722914763/500000000000)⟩, ⟨28, false, (10615673139/20000000000)⟩, ⟨27, false, (21168603137/40000000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (132846218919/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (111026794767/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (68847/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 23, 24, 28, 33, 35, 36, 39, 49, 53, 55, 57, 58, 59, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [15, 53, 31, 63, 64, 13], ⟨157, true, (132703/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [16, 54, 32, 64, 25, 55, 18], ⟨179, true, (161/1600)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 20, 16, 58, 31, 7], ⟨247, true, (138259/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [36, 54, 55, 2, 33, 31, 24], ⟨37, true, (17739/50000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [37, 55, 56, 3, 20, 11, 79], ⟨67, true, (53839/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [38, 56, 57, 4, 32, 79, 77], ⟨237, true, (144223/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [39, 57, 58, 5, 32, 68, 25], ⟨367, true, (127537/1000000)⟩⟩, ⟨.polynomial 45, [2, 60], ⟨35, true, (88441/125000)⟩⟩]
def state18 : List Endpoint := [⟨35, true, (88441/125000)⟩, ⟨367, true, (127537/1000000)⟩, ⟨237, true, (144223/1000000)⟩, ⟨67, true, (53839/500000)⟩, ⟨37, true, (17739/50000)⟩, ⟨247, true, (138259/1000000)⟩, ⟨179, true, (161/1600)⟩, ⟨157, true, (132703/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 46, [76, 22], ⟨124, true, (14109/20000)⟩⟩, ⟨.polynomial 47, [77, 23], ⟨249, true, (14109/20000)⟩⟩, ⟨.polynomial 50, [88, 17, 72], ⟨13, true, (306569/1000000)⟩⟩, ⟨.polynomial 51, [89, 86, 30], ⟨38, true, (20411/62500)⟩⟩, ⟨.polynomial 52, [89, 18, 68], ⟨14, true, (92603/250000)⟩⟩, ⟨.polynomial 68, [13, 35, 65], ⟨58, true, (403239/1000000)⟩⟩, ⟨.polynomial 53, [8, 84, 77], ⟨235, true, (330223/1000000)⟩⟩, ⟨.polynomial 54, [12, 85, 74], ⟨245, true, (324259/1000000)⟩⟩]
def state19 : List Endpoint := [⟨245, true, (324259/1000000)⟩, ⟨235, true, (330223/1000000)⟩, ⟨58, true, (403239/1000000)⟩, ⟨14, true, (92603/250000)⟩, ⟨38, true, (20411/62500)⟩, ⟨13, true, (306569/1000000)⟩, ⟨249, true, (14109/20000)⟩, ⟨124, true, (14109/20000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 55, [86, 27, 68], ⟨258, true, (89823/250000)⟩⟩, ⟨.polynomial 56, [88, 84, 25], ⟨259, true, (401427/1000000)⟩⟩, ⟨.polynomial 57, [87, 86, 36], ⟨127, true, (332913/1000000)⟩⟩, ⟨.polynomial 58, [87, 86, 28], ⟨279, true, (15563/50000)⟩⟩, ⟨.polynomial 59, [83, 13, 73], ⟨356, true, (313537/1000000)⟩⟩, ⟨.polynomial 60, [77, 22, 72], ⟨148, true, (301223/1000000)⟩⟩, ⟨.polynomial 61, [21, 74, 73], ⟨158, true, (318703/1000000)⟩⟩, ⟨.polynomial 62, [76, 75, 35], ⟨568, true, (317521/1000000)⟩⟩]
def state20 : List Endpoint := [⟨568, true, (317521/1000000)⟩, ⟨158, true, (318703/1000000)⟩, ⟨148, true, (301223/1000000)⟩, ⟨356, true, (313537/1000000)⟩, ⟨279, true, (15563/50000)⟩, ⟨127, true, (332913/1000000)⟩, ⟨259, true, (401427/1000000)⟩, ⟨258, true, (89823/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 69, [16, 100, 13, 44, 68], ⟨15, true, (2601/20000)⟩⟩, ⟨.polynomial 0, [17, 100, 103, 11, 70], ⟨56, true, (186243/1000000)⟩⟩, ⟨.polynomial 1, [100, 51, 98, 17, 62], ⟨234, true, (14631/125000)⟩⟩, ⟨.polynomial 2, [11, 94, 17, 98, 64], ⟨246, true, (32649/250000)⟩⟩, ⟨.polynomial 70, [109, 91, 24, 13, 74], ⟨237, true, (72947/500000)⟩⟩, ⟨.polynomial 3, [21, 94, 17, 95, 76], ⟨358, true, (68253/500000)⟩⟩, ⟨.polynomial 4, [19, 0, 18, 94, 76], ⟨138, true, (258773/1000000)⟩⟩, ⟨.polynomial 6, [4, 9, 22, 96, 66], ⟨248, true, (29079/250000)⟩⟩]
def state21 : List Endpoint := [⟨248, true, (29079/250000)⟩, ⟨138, true, (258773/1000000)⟩, ⟨358, true, (68253/500000)⟩, ⟨237, true, (72947/500000)⟩, ⟨246, true, (32649/250000)⟩, ⟨234, true, (14631/125000)⟩, ⟨56, true, (186243/1000000)⟩, ⟨15, true, (2601/20000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 71, [23, 46, 4, 88, 36], ⟨247, true, (139543/1000000)⟩⟩, ⟨.polynomial 7, [25, 86, 7, 96, 48], ⟨57, true, (30197/200000)⟩⟩, ⟨.polynomial 9, [114, 57, 110, 25, 76], ⟨129, true, (105663/1000000)⟩⟩, ⟨.polynomial 13, [25, 89, 0, 92, 72], ⟨149, true, (102871/1000000)⟩⟩, ⟨.polynomial 64, [107, 24, 12, 117, 19, 114, 82], ⟨268, true, (21643/200000)⟩⟩, ⟨.polynomial 17, [28, 112, 15, 116, 5, 44, 73], ⟨46, true, (129167/1000000)⟩⟩, ⟨.polynomial 65, [16, 34, 7, 115, 103, 44, 73], ⟨78, true, (17077/100000)⟩⟩, ⟨.polynomial 26, [31, 40, 9, 116, 27, 98, 80], ⟨347, true, (15131/100000)⟩⟩]
def state22 : List Endpoint := [⟨347, true, (15131/100000)⟩, ⟨78, true, (17077/100000)⟩, ⟨46, true, (129167/1000000)⟩, ⟨268, true, (21643/200000)⟩, ⟨149, true, (102871/1000000)⟩, ⟨129, true, (105663/1000000)⟩, ⟨57, true, (30197/200000)⟩, ⟨247, true, (139543/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨347, true, (15131/100000)⟩, ⟨78, true, (17077/100000)⟩, ⟨46, true, (129167/1000000)⟩, ⟨268, true, (21643/200000)⟩, ⟨149, true, (102871/1000000)⟩, ⟨129, true, (105663/1000000)⟩, ⟨57, true, (30197/200000)⟩, ⟨247, true, (139543/1000000)⟩, ⟨248, true, (29079/250000)⟩, ⟨138, true, (258773/1000000)⟩, ⟨358, true, (68253/500000)⟩, ⟨237, true, (72947/500000)⟩, ⟨246, true, (32649/250000)⟩, ⟨234, true, (14631/125000)⟩, ⟨15, true, (2601/20000)⟩, ⟨568, true, (317521/1000000)⟩, ⟨158, true, (318703/1000000)⟩, ⟨148, true, (301223/1000000)⟩, ⟨356, true, (313537/1000000)⟩, ⟨279, true, (15563/50000)⟩, ⟨127, true, (332913/1000000)⟩, ⟨259, true, (401427/1000000)⟩, ⟨14, true, (92603/250000)⟩, ⟨38, true, (20411/62500)⟩, ⟨13, true, (306569/1000000)⟩, ⟨249, true, (14109/20000)⟩, ⟨124, true, (14109/20000)⟩, ⟨35, true, (88441/125000)⟩, ⟨367, true, (127537/1000000)⟩, ⟨67, true, (53839/500000)⟩, ⟨37, true, (17739/50000)⟩, ⟨179, true, (161/1600)⟩, ⟨157, true, (132703/1000000)⟩, ⟨478, true, (115223/1000000)⟩, ⟨468, true, (8799/62500)⟩, ⟨346, true, (83977/500000)⟩, ⟨17, true, (46103/250000)⟩, ⟨378, true, (143557/1000000)⟩, ⟨368, true, (4393/31250)⟩, ⟨127, false, (315717/500000)⟩, ⟨158, false, (19075148733/25000000000)⟩, ⟨135, false, (431153/500000)⟩, ⟨134, false, (433576590873/500000000000)⟩, ⟨128, false, (8333727293/10000000000)⟩, ⟨259, false, (183319/250000)⟩, ⟨249, false, (87097/100000)⟩, ⟨124, false, (87179696009/100000000000)⟩, ⟨123, false, (160074700757/250000000000)⟩, ⟨58, false, (823406913711/1000000000000)⟩, ⟨14, false, (710603/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (793141651/1000000000)⟩, ⟨38, false, (138664284717/250000000000)⟩, ⟨35, false, (431153/500000)⟩, ⟨34, false, (405722914763/500000000000)⟩, ⟨28, false, (10615673139/20000000000)⟩, ⟨27, false, (21168603137/40000000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (132846218919/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (111026794767/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (68847/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 27, 28, 29, 30, 31, 32, 33, 35, 36, 38, 39, 41, 42, 43, 46, 50, 59, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 27, [27, 58, 10, 36, 23, 32, 48], ⟨137, true, (40779/250000)⟩⟩, ⟨.polynomial 29, [72, 83, 15, 39, 25, 16, 54], ⟨168, true, (96979/500000)⟩⟩, ⟨.polynomial 72, [6, 5, 7, 36, 27, 0, 48], ⟨689, true, (186781/1000000)⟩⟩, ⟨.polynomial 66, [89, 85, 6], ⟨28, true, (58843/200000)⟩⟩, ⟨.polynomial 73, [89, 6, 39], ⟨34, true, (390121/1000000)⟩⟩, ⟨.polynomial 34, [11, 6, 64], ⟨58, true, (82951/200000)⟩⟩, ⟨.polynomial 35, [17, 83, 76], ⟨235, true, (165947/500000)⟩⟩, ⟨.polynomial 36, [14, 84, 73], ⟨245, true, (325543/1000000)⟩⟩]
def state23 : List Endpoint := [⟨245, true, (325543/1000000)⟩, ⟨235, true, (165947/500000)⟩, ⟨58, true, (82951/200000)⟩, ⟨34, true, (390121/1000000)⟩, ⟨28, true, (58843/200000)⟩, ⟨689, true, (186781/1000000)⟩, ⟨168, true, (96979/500000)⟩, ⟨137, true, (40779/250000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 39, [84, 11, 6], ⟨128, true, (395173/1000000)⟩⟩, ⟨.polynomial 74, [12, 83, 6], ⟨289, true, (96999/250000)⟩⟩, ⟨.polynomial 67, [31, 67], ⟨59, true, (130669/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,4, false⟩, [67, 86, 40, 97, 6, 24, 11], ⟨346, true, (10691/62500)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [68, 87, 41, 98, 35, 91, 49], ⟨368, true, (142931/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [68, 16, 95, 99, 35, 39, 30], ⟨146, true, (193077/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [69, 17, 96, 100, 50, 34, 72], ⟨167, true, (19209/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [68, 85, 21, 45, 103, 8], ⟨237, true, (146581/1000000)⟩⟩]
def state24 : List Endpoint := [⟨237, true, (146581/1000000)⟩, ⟨167, true, (19209/125000)⟩, ⟨146, true, (193077/500000)⟩, ⟨368, true, (142931/1000000)⟩, ⟨346, true, (10691/62500)⟩, ⟨59, true, (130669/1000000)⟩, ⟨289, true, (96999/250000)⟩, ⟨128, true, (395173/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [68, 3, 98, 101, 43, 10], ⟨56, true, (94087/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [69, 4, 99, 102, 70, 27], ⟨356, false, (550251/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [70, 5, 100, 103, 102, 18, 51], ⟨467, true, (106503/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [71, 6, 101, 104, 33, 90, 35], ⟨156, true, (46591/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [70, 86, 26, 104, 102, 54, 35], ⟨678, true, (133717/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [70, 84, 57, 105, 17, 29, 12], ⟨278, true, (176093/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [71, 85, 58, 106, 45, 94, 31], ⟨378, true, (9079/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [70, 92, 99, 103, 42, 91, 54], ⟨679, true, (7863/62500)⟩⟩]
def state25 : List Endpoint := [⟨679, true, (7863/62500)⟩, ⟨378, true, (9079/62500)⟩, ⟨278, true, (176093/1000000)⟩, ⟨678, true, (133717/1000000)⟩, ⟨156, true, (46591/200000)⟩, ⟨467, true, (106503/1000000)⟩, ⟨356, false, (550251/1000000)⟩, ⟨56, true, (94087/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [70, 10, 100, 36, 49, 28], ⟨469, true, (163941/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [71, 11, 101, 37, 46, 89, 86], ⟨569, true, (114807/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [71, 1, 100, 38, 113, 48, 109], ⟨16, true, (122621/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [72, 89, 46, 34, 114, 49, 110], ⟨17, true, (192139/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [72, 2, 102, 106, 20, 53], ⟨246, true, (65379/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [73, 3, 103, 107, 75, 96, 33], ⟨146, false, (124153/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [69, 15, 105, 106, 38, 47, 63], ⟨468, true, (142883/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [72, 63, 30, 101, 103, 96, 48], ⟨478, true, (1804/15625)⟩⟩]
def state26 : List Endpoint := [⟨478, true, (1804/15625)⟩, ⟨468, true, (142883/1000000)⟩, ⟨146, false, (124153/200000)⟩, ⟨246, true, (65379/500000)⟩, ⟨17, true, (192139/1000000)⟩, ⟨16, true, (122621/1000000)⟩, ⟨569, true, (114807/500000)⟩, ⟨469, true, (163941/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨478, true, (1804/15625)⟩, ⟨468, true, (142883/1000000)⟩, ⟨146, false, (124153/200000)⟩, ⟨246, true, (65379/500000)⟩, ⟨17, true, (192139/1000000)⟩, ⟨16, true, (122621/1000000)⟩, ⟨569, true, (114807/500000)⟩, ⟨679, true, (7863/62500)⟩, ⟨378, true, (9079/62500)⟩, ⟨278, true, (176093/1000000)⟩, ⟨678, true, (133717/1000000)⟩, ⟨156, true, (46591/200000)⟩, ⟨467, true, (106503/1000000)⟩, ⟨356, false, (550251/1000000)⟩, ⟨56, true, (94087/500000)⟩, ⟨237, true, (146581/1000000)⟩, ⟨167, true, (19209/125000)⟩, ⟨368, true, (142931/1000000)⟩, ⟨346, true, (10691/62500)⟩, ⟨59, true, (130669/1000000)⟩, ⟨289, true, (96999/250000)⟩, ⟨28, true, (58843/200000)⟩, ⟨78, true, (17077/100000)⟩, ⟨46, true, (129167/1000000)⟩, ⟨149, true, (102871/1000000)⟩, ⟨129, true, (105663/1000000)⟩, ⟨248, true, (29079/250000)⟩, ⟨356, true, (313537/1000000)⟩, ⟨38, true, (20411/62500)⟩, ⟨13, true, (306569/1000000)⟩, ⟨124, true, (14109/20000)⟩, ⟨35, true, (88441/125000)⟩, ⟨367, true, (127537/1000000)⟩, ⟨127, false, (315717/500000)⟩, ⟨158, false, (19075148733/25000000000)⟩, ⟨135, false, (431153/500000)⟩, ⟨134, false, (433576590873/500000000000)⟩, ⟨128, false, (8333727293/10000000000)⟩, ⟨259, false, (183319/250000)⟩, ⟨249, false, (87097/100000)⟩, ⟨124, false, (87179696009/100000000000)⟩, ⟨58, false, (823406913711/1000000000000)⟩, ⟨14, false, (710603/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (793141651/1000000000)⟩, ⟨38, false, (138664284717/250000000000)⟩, ⟨35, false, (431153/500000)⟩, ⟨34, false, (405722914763/500000000000)⟩, ⟨28, false, (10615673139/20000000000)⟩, ⟨27, false, (21168603137/40000000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (132846218919/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (111026794767/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (68847/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 28, 33, 34, 36, 37, 40, 50, 55, 56, 58, 59, 60, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [13, 53, 32, 62, 31, 14], ⟨57, true, (30277/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [14, 54, 33, 63, 64, 12], ⟨157, true, (133197/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 18, 14, 58, 32, 5], ⟨247, true, (140621/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [37, 54, 55, 1, 34, 32, 31], ⟨37, true, (358933/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [38, 55, 56, 2, 18, 9, 77], ⟨67, true, (10821/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [39, 56, 57, 3, 32, 66, 22], ⟨367, true, (32149/250000)⟩⟩, ⟨.polynomial 45, [1, 59], ⟨35, true, (35403/50000)⟩⟩, ⟨.polynomial 46, [74, 19], ⟨124, true, (706353/1000000)⟩⟩]
def state27 : List Endpoint := [⟨124, true, (706353/1000000)⟩, ⟨35, true, (35403/50000)⟩, ⟨367, true, (32149/250000)⟩, ⟨67, true, (10821/100000)⟩, ⟨37, true, (358933/1000000)⟩, ⟨247, true, (140621/1000000)⟩, ⟨157, true, (133197/1000000)⟩, ⟨57, true, (30277/200000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 47, [75, 20], ⟨249, true, (706353/1000000)⟩⟩, ⟨.polynomial 48, [86, 32, 12], ⟨24, true, (14117/40000)⟩⟩, ⟨.polynomial 49, [86, 33, 28], ⟨34, true, (393223/1000000)⟩⟩, ⟨.polynomial 50, [87, 16, 72], ⟨13, true, (308621/1000000)⟩⟩, ⟨.polynomial 51, [88, 85, 29], ⟨38, true, (328931/1000000)⟩⟩, ⟨.polynomial 52, [88, 17, 69], ⟨14, true, (378139/1000000)⟩⟩, ⟨.polynomial 68, [13, 36, 66], ⟨58, true, (83031/200000)⟩⟩, ⟨.polynomial 53, [30, 84, 77], ⟨235, true, (332581/1000000)⟩⟩]
def state28 : List Endpoint := [⟨235, true, (332581/1000000)⟩, ⟨58, true, (83031/200000)⟩, ⟨14, true, (378139/1000000)⟩, ⟨38, true, (328931/1000000)⟩, ⟨13, true, (308621/1000000)⟩, ⟨34, true, (393223/1000000)⟩, ⟨24, true, (14117/40000)⟩, ⟨249, true, (706353/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 54, [13, 85, 75], ⟨245, true, (326621/1000000)⟩⟩, ⟨.polynomial 55, [86, 26, 69], ⟨258, true, (362093/1000000)⟩⟩, ⟨.polynomial 56, [88, 84, 24], ⟨259, true, (207807/500000)⟩⟩, ⟨.polynomial 57, [87, 86, 35], ⟨127, true, (42459/125000)⟩⟩, ⟨.polynomial 58, [87, 86, 27], ⟨279, true, (4872/15625)⟩⟩, ⟨.polynomial 59, [83, 15, 74], ⟨356, true, (78649/250000)⟩⟩, ⟨.polynomial 60, [78, 22, 73], ⟨148, true, (18841/62500)⟩⟩, ⟨.polynomial 61, [21, 75, 74], ⟨158, true, (319197/1000000)⟩⟩]
def state29 : List Endpoint := [⟨158, true, (319197/1000000)⟩, ⟨148, true, (18841/62500)⟩, ⟨356, true, (78649/250000)⟩, ⟨279, true, (4872/15625)⟩, ⟨127, true, (42459/125000)⟩, ⟨259, true, (207807/500000)⟩, ⟨258, true, (362093/1000000)⟩, ⟨245, true, (326621/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 62, [77, 76, 34], ⟨568, true, (319717/1000000)⟩⟩, ⟨.polynomial 69, [18, 99, 13, 44, 69], ⟨15, true, (33467/250000)⟩⟩, ⟨.polynomial 0, [19, 99, 102, 11, 71], ⟨56, true, (18833/100000)⟩⟩, ⟨.polynomial 75, [17, 52, 105, 18, 67], ⟨29, true, (59063/500000)⟩⟩, ⟨.polynomial 1, [100, 54, 99, 20, 65], ⟨234, true, (58883/500000)⟩⟩, ⟨.polynomial 2, [12, 95, 20, 99, 67], ⟨246, true, (13101/100000)⟩⟩, ⟨.polynomial 70, [109, 92, 26, 14, 76], ⟨237, true, (74233/500000)⟩⟩, ⟨.polynomial 3, [24, 95, 18, 96, 78], ⟨358, true, (136967/1000000)⟩⟩]
def state30 : List Endpoint := [⟨358, true, (136967/1000000)⟩, ⟨237, true, (74233/500000)⟩, ⟨246, true, (13101/100000)⟩, ⟨234, true, (58883/500000)⟩, ⟨29, true, (59063/500000)⟩, ⟨56, true, (18833/100000)⟩, ⟨15, true, (33467/250000)⟩, ⟨568, true, (319717/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 4, [20, 0, 19, 95, 78], ⟨138, true, (260779/1000000)⟩⟩, ⟨.polynomial 63, [22, 10, 19, 97, 69], ⟨48, true, (177253/1000000)⟩⟩, ⟨.polynomial 6, [5, 11, 26, 98, 70], ⟨248, true, (58347/500000)⟩⟩, ⟨.polynomial 71, [27, 47, 5, 91, 37], ⟨247, true, (70407/500000)⟩⟩, ⟨.polynomial 7, [29, 89, 9, 98, 49], ⟨57, true, (75751/500000)⟩⟩, ⟨.polynomial 9, [115, 61, 111, 29, 79], ⟨129, true, (105907/1000000)⟩⟩, ⟨.polynomial 10, [26, 15, 24, 5, 74], ⟨18, true, (110503/500000)⟩⟩, ⟨.polynomial 13, [30, 93, 1, 96, 77], ⟨149, true, (103017/1000000)⟩⟩]
def state31 : List Endpoint := [⟨149, true, (103017/1000000)⟩, ⟨18, true, (110503/500000)⟩, ⟨129, true, (105907/1000000)⟩, ⟨57, true, (75751/500000)⟩, ⟨247, true, (70407/500000)⟩, ⟨248, true, (58347/500000)⟩, ⟨48, true, (177253/1000000)⟩, ⟨138, true, (260779/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨149, true, (103017/1000000)⟩, ⟨18, true, (110503/500000)⟩, ⟨129, true, (105907/1000000)⟩, ⟨57, true, (75751/500000)⟩, ⟨247, true, (70407/500000)⟩, ⟨248, true, (58347/500000)⟩, ⟨48, true, (177253/1000000)⟩, ⟨138, true, (260779/1000000)⟩, ⟨358, true, (136967/1000000)⟩, ⟨237, true, (74233/500000)⟩, ⟨246, true, (13101/100000)⟩, ⟨29, true, (59063/500000)⟩, ⟨15, true, (33467/250000)⟩, ⟨568, true, (319717/1000000)⟩, ⟨158, true, (319197/1000000)⟩, ⟨148, true, (18841/62500)⟩, ⟨356, true, (78649/250000)⟩, ⟨279, true, (4872/15625)⟩, ⟨127, true, (42459/125000)⟩, ⟨259, true, (207807/500000)⟩, ⟨258, true, (362093/1000000)⟩, ⟨14, true, (378139/1000000)⟩, ⟨38, true, (328931/1000000)⟩, ⟨13, true, (308621/1000000)⟩, ⟨249, true, (706353/1000000)⟩, ⟨124, true, (706353/1000000)⟩, ⟨35, true, (35403/50000)⟩, ⟨367, true, (32149/250000)⟩, ⟨67, true, (10821/100000)⟩, ⟨37, true, (358933/1000000)⟩, ⟨157, true, (133197/1000000)⟩, ⟨478, true, (1804/15625)⟩, ⟨468, true, (142883/1000000)⟩, ⟨17, true, (192139/1000000)⟩, ⟨16, true, (122621/1000000)⟩, ⟨378, true, (9079/62500)⟩, ⟨368, true, (142931/1000000)⟩, ⟨289, true, (96999/250000)⟩, ⟨28, true, (58843/200000)⟩, ⟨127, false, (315717/500000)⟩, ⟨158, false, (19075148733/25000000000)⟩, ⟨135, false, (431153/500000)⟩, ⟨134, false, (433576590873/500000000000)⟩, ⟨128, false, (8333727293/10000000000)⟩, ⟨259, false, (183319/250000)⟩, ⟨249, false, (87097/100000)⟩, ⟨124, false, (87179696009/100000000000)⟩, ⟨58, false, (823406913711/1000000000000)⟩, ⟨14, false, (710603/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (793141651/1000000000)⟩, ⟨38, false, (138664284717/250000000000)⟩, ⟨35, false, (431153/500000)⟩, ⟨34, false, (405722914763/500000000000)⟩, ⟨28, false, (10615673139/20000000000)⟩, ⟨27, false, (21168603137/40000000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (132846218919/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (111026794767/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (68847/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 27, 28, 31, 32, 33, 34, 35, 36, 38, 40, 41, 44, 45, 48, 57, 60, 61, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 64, [76, 22, 13, 85, 20, 82, 52], ⟨268, true, (6813/62500)⟩⟩, ⟨.polynomial 17, [26, 80, 16, 84, 6, 35, 44], ⟨46, true, (32409/250000)⟩⟩, ⟨.polynomial 65, [17, 31, 9, 83, 72, 35, 44], ⟨78, true, (173353/1000000)⟩⟩, ⟨.polynomial 20, [3, 41, 5, 9, 27, 4, 49], ⟨89, true, (58841/250000)⟩⟩, ⟨.polynomial 21, [77, 0, 21, 83, 76, 1, 58], ⟨679, true, (25249/200000)⟩⟩, ⟨.polynomial 76, [43, 5, 42, 26, 16, 20, 51], ⟨89, true, (3811/15625)⟩⟩, ⟨.polynomial 26, [32, 37, 14, 87, 28, 71, 53], ⟨347, true, (151903/1000000)⟩⟩, ⟨.polynomial 27, [33, 64, 15, 40, 29, 37, 54], ⟨137, true, (165141/1000000)⟩⟩]
def state32 : List Endpoint := [⟨137, true, (165141/1000000)⟩, ⟨347, true, (151903/1000000)⟩, ⟨89, true, (3811/15625)⟩, ⟨679, true, (25249/200000)⟩, ⟨89, true, (58841/250000)⟩, ⟨78, true, (173353/1000000)⟩, ⟨46, true, (32409/250000)⟩, ⟨268, true, (6813/62500)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 29, [77, 87, 20, 44, 31, 21, 60], ⟨168, true, (196487/1000000)⟩⟩, ⟨.polynomial 72, [9, 8, 11, 41, 33, 0, 55], ⟨689, true, (189437/1000000)⟩⟩, ⟨.polynomial 66, [93, 89, 9], ⟨28, true, (9219/31250)⟩⟩, ⟨.polynomial 34, [14, 8, 69], ⟨58, true, (83571/200000)⟩⟩, ⟨.polynomial 35, [21, 87, 80], ⟨235, true, (167233/500000)⟩⟩, ⟨.polynomial 36, [17, 88, 78], ⟨245, true, (163407/500000)⟩⟩, ⟨.polynomial 39, [88, 13, 5], ⟨128, true, (79699/200000)⟩⟩, ⟨.polynomial 40, [88, 87, 10], ⟨279, true, (62449/200000)⟩⟩]
def state33 : List Endpoint := [⟨279, true, (62449/200000)⟩, ⟨128, true, (79699/200000)⟩, ⟨245, true, (163407/500000)⟩, ⟨235, true, (167233/500000)⟩, ⟨58, true, (83571/200000)⟩, ⟨28, true, (9219/31250)⟩, ⟨689, true, (189437/1000000)⟩, ⟨168, true, (196487/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 74, [15, 88, 6], ⟨289, true, (78289/200000)⟩⟩, ⟨.polynomial 67, [36, 73], ⟨59, true, (135287/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [73, 91, 46, 101, 40, 95, 53], ⟨368, true, (28729/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [73, 18, 98, 102, 40, 44, 34], ⟨146, true, (388147/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [74, 19, 99, 103, 53, 38, 77], ⟨167, true, (7829/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [73, 89, 24, 50, 106, 8], ⟨237, true, (597/4000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [73, 3, 101, 104, 48, 10], ⟨56, true, (188783/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [74, 4, 102, 105, 75, 31], ⟨356, false, (550173/1000000)⟩⟩]
def state34 : List Endpoint := [⟨356, false, (550173/1000000)⟩, ⟨56, true, (188783/1000000)⟩, ⟨237, true, (597/4000)⟩, ⟨167, true, (7829/50000)⟩, ⟨146, true, (388147/1000000)⟩, ⟨368, true, (28729/200000)⟩, ⟨59, true, (135287/1000000)⟩, ⟨289, true, (78289/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [75, 5, 103, 106, 105, 17, 55], ⟨467, true, (106641/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [76, 6, 104, 107, 37, 94, 39], ⟨156, true, (29447/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [75, 91, 29, 107, 105, 58, 39], ⟨678, true, (13451/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [75, 89, 60, 108, 16, 32, 12], ⟨278, true, (176911/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [76, 90, 61, 109, 50, 98, 35], ⟨378, true, (29167/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [75, 9, 103, 39, 53, 29], ⟨469, true, (329967/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [76, 10, 104, 40, 49, 93, 90], ⟨569, true, (59159/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [76, 1, 103, 41, 115, 52, 111], ⟨16, true, (61723/500000)⟩⟩]
def state35 : List Endpoint := [⟨16, true, (61723/500000)⟩, ⟨569, true, (59159/250000)⟩, ⟨469, true, (329967/1000000)⟩, ⟨378, true, (29167/200000)⟩, ⟨278, true, (176911/1000000)⟩, ⟨678, true, (13451/100000)⟩, ⟨156, true, (29447/125000)⟩, ⟨467, true, (106641/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨16, true, (61723/500000)⟩, ⟨569, true, (59159/250000)⟩, ⟨378, true, (29167/200000)⟩, ⟨278, true, (176911/1000000)⟩, ⟨678, true, (13451/100000)⟩, ⟨156, true, (29447/125000)⟩, ⟨467, true, (106641/1000000)⟩, ⟨356, false, (550173/1000000)⟩, ⟨56, true, (188783/1000000)⟩, ⟨237, true, (597/4000)⟩, ⟨167, true, (7829/50000)⟩, ⟨146, true, (388147/1000000)⟩, ⟨368, true, (28729/200000)⟩, ⟨59, true, (135287/1000000)⟩, ⟨289, true, (78289/200000)⟩, ⟨279, true, (62449/200000)⟩, ⟨245, true, (163407/500000)⟩, ⟨28, true, (9219/31250)⟩, ⟨137, true, (165141/1000000)⟩, ⟨89, true, (3811/15625)⟩, ⟨78, true, (173353/1000000)⟩, ⟨46, true, (32409/250000)⟩, ⟨149, true, (103017/1000000)⟩, ⟨129, true, (105907/1000000)⟩, ⟨247, true, (70407/500000)⟩, ⟨248, true, (58347/500000)⟩, ⟨148, true, (18841/62500)⟩, ⟨356, true, (78649/250000)⟩, ⟨14, true, (378139/1000000)⟩, ⟨38, true, (328931/1000000)⟩, ⟨13, true, (308621/1000000)⟩, ⟨249, true, (706353/1000000)⟩, ⟨124, true, (706353/1000000)⟩, ⟨35, true, (35403/50000)⟩, ⟨367, true, (32149/250000)⟩, ⟨157, true, (133197/1000000)⟩, ⟨478, true, (1804/15625)⟩, ⟨127, false, (315717/500000)⟩, ⟨158, false, (19075148733/25000000000)⟩, ⟨135, false, (431153/500000)⟩, ⟨134, false, (433576590873/500000000000)⟩, ⟨128, false, (8333727293/10000000000)⟩, ⟨259, false, (183319/250000)⟩, ⟨249, false, (87097/100000)⟩, ⟨124, false, (87179696009/100000000000)⟩, ⟨58, false, (823406913711/1000000000000)⟩, ⟨14, false, (710603/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (793141651/1000000000)⟩, ⟨38, false, (138664284717/250000000000)⟩, ⟨35, false, (431153/500000)⟩, ⟨34, false, (405722914763/500000000000)⟩, ⟨28, false, (10615673139/20000000000)⟩, ⟨27, false, (21168603137/40000000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (132846218919/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (111026794767/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (68847/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 21, 24, 26, 29, 30, 32, 34, 36, 37, 47, 48, 53, 54, 55, 56, 57, 58, 59, 62, 63, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [43, 59, 15, 24, 82, 28, 78], ⟨17, true, (195223/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [43, 2, 71, 75, 17, 32], ⟨246, true, (65517/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [44, 3, 72, 76, 46, 66, 24], ⟨146, false, (620747/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [40, 13, 74, 75, 28, 29, 39], ⟨468, true, (143157/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [43, 39, 22, 70, 72, 66, 30], ⟨478, true, (57741/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [12, 62, 39, 71, 38, 13], ⟨57, true, (379/2500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [13, 63, 40, 72, 73, 11], ⟨157, true, (133659/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 17, 13, 67, 39, 5], ⟨247, true, (140979/1000000)⟩⟩]
def state36 : List Endpoint := [⟨247, true, (140979/1000000)⟩, ⟨157, true, (133659/1000000)⟩, ⟨57, true, (379/2500)⟩, ⟨478, true, (57741/500000)⟩, ⟨468, true, (143157/1000000)⟩, ⟨146, false, (620747/1000000)⟩, ⟨246, true, (65517/500000)⟩, ⟨17, true, (195223/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [46, 63, 64, 1, 41, 38, 37], ⟨37, true, (11277/31250)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [47, 64, 65, 2, 17, 9, 86], ⟨67, true, (21677/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [48, 65, 66, 3, 37, 75, 22], ⟨367, true, (128881/1000000)⟩⟩, ⟨.polynomial 45, [1, 68], ⟨35, true, (141647/200000)⟩⟩, ⟨.polynomial 46, [83, 18], ⟨124, true, (706491/1000000)⟩⟩, ⟨.polynomial 47, [84, 19], ⟨249, true, (706491/1000000)⟩⟩, ⟨.polynomial 48, [95, 35, 12], ⟨24, true, (35367/100000)⟩⟩, ⟨.polynomial 50, [95, 15, 80], ⟨13, true, (154723/500000)⟩⟩]
def state37 : List Endpoint := [⟨13, true, (154723/500000)⟩, ⟨24, true, (35367/100000)⟩, ⟨249, true, (706491/1000000)⟩, ⟨124, true, (706491/1000000)⟩, ⟨35, true, (141647/200000)⟩, ⟨367, true, (128881/1000000)⟩, ⟨67, true, (21677/200000)⟩, ⟨37, true, (11277/31250)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 51, [96, 93, 28], ⟨38, true, (65929/200000)⟩⟩, ⟨.polynomial 52, [96, 16, 77], ⟨14, true, (381223/1000000)⟩⟩, ⟨.polynomial 68, [12, 38, 74], ⟨58, true, (417953/1000000)⟩⟩, ⟨.polynomial 53, [28, 92, 85], ⟨235, true, (1341/4000)⟩⟩, ⟨.polynomial 54, [12, 93, 83], ⟨245, true, (326979/1000000)⟩⟩, ⟨.polynomial 55, [94, 24, 77], ⟨258, true, (362911/1000000)⟩⟩, ⟨.polynomial 56, [96, 92, 23], ⟨259, true, (105659/250000)⟩⟩, ⟨.polynomial 57, [95, 94, 33], ⟨127, true, (17129/50000)⟩⟩]
def state38 : List Endpoint := [⟨127, true, (17129/50000)⟩, ⟨259, true, (105659/250000)⟩, ⟨258, true, (362911/1000000)⟩, ⟨245, true, (326979/1000000)⟩, ⟨235, true, (1341/4000)⟩, ⟨58, true, (417953/1000000)⟩, ⟨14, true, (381223/1000000)⟩, ⟨38, true, (65929/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 59, [90, 13, 81], ⟨356, true, (314881/1000000)⟩⟩, ⟨.polynomial 77, [88, 31, 82], ⟨456, true, (292641/1000000)⟩⟩, ⟨.polynomial 60, [86, 21, 81], ⟨148, true, (150741/500000)⟩⟩, ⟨.polynomial 62, [84, 83, 31], ⟨568, true, (32051/100000)⟩⟩, ⟨.polynomial 69, [16, 106, 12, 41, 76], ⟨15, true, (67913/500000)⟩⟩, ⟨.polynomial 0, [17, 106, 109, 10, 78], ⟨56, true, (188829/1000000)⟩⟩, ⟨.polynomial 75, [15, 53, 112, 16, 74], ⟨29, true, (11833/100000)⟩⟩, ⟨.polynomial 1, [107, 56, 106, 18, 72], ⟨234, true, (117907/1000000)⟩⟩]
def state39 : List Endpoint := [⟨234, true, (117907/1000000)⟩, ⟨29, true, (11833/100000)⟩, ⟨56, true, (188829/1000000)⟩, ⟨15, true, (67913/500000)⟩, ⟨568, true, (32051/100000)⟩, ⟨148, true, (150741/500000)⟩, ⟨456, true, (292641/1000000)⟩, ⟨356, true, (314881/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 2, [11, 102, 18, 106, 74], ⟨246, true, (131073/1000000)⟩⟩, ⟨.polynomial 70, [116, 99, 24, 13, 83], ⟨237, true, (150327/1000000)⟩⟩, ⟨.polynomial 3, [22, 102, 17, 103, 85], ⟨358, true, (34277/250000)⟩⟩, ⟨.polynomial 4, [19, 0, 18, 102, 85], ⟨138, true, (13071/50000)⟩⟩, ⟨.polynomial 6, [4, 9, 23, 104, 76], ⟨248, true, (116761/1000000)⟩⟩, ⟨.polynomial 71, [24, 43, 4, 97, 34], ⟨247, true, (8813/62500)⟩⟩, ⟨.polynomial 7, [26, 95, 8, 104, 45], ⟨57, true, (151637/1000000)⟩⟩, ⟨.polynomial 9, [121, 61, 117, 26, 85], ⟨129, true, (13243/125000)⟩⟩]
def state40 : List Endpoint := [⟨129, true, (13243/125000)⟩, ⟨57, true, (151637/1000000)⟩, ⟨247, true, (8813/62500)⟩, ⟨248, true, (116761/1000000)⟩, ⟨138, true, (13071/50000)⟩, ⟨358, true, (34277/250000)⟩, ⟨237, true, (150327/1000000)⟩, ⟨246, true, (131073/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨129, true, (13243/125000)⟩, ⟨57, true, (151637/1000000)⟩, ⟨247, true, (8813/62500)⟩, ⟨248, true, (116761/1000000)⟩, ⟨138, true, (13071/50000)⟩, ⟨358, true, (34277/250000)⟩, ⟨237, true, (150327/1000000)⟩, ⟨246, true, (131073/1000000)⟩, ⟨29, true, (11833/100000)⟩, ⟨15, true, (67913/500000)⟩, ⟨568, true, (32051/100000)⟩, ⟨148, true, (150741/500000)⟩, ⟨456, true, (292641/1000000)⟩, ⟨356, true, (314881/1000000)⟩, ⟨127, true, (17129/50000)⟩, ⟨259, true, (105659/250000)⟩, ⟨258, true, (362911/1000000)⟩, ⟨14, true, (381223/1000000)⟩, ⟨38, true, (65929/200000)⟩, ⟨13, true, (154723/500000)⟩, ⟨249, true, (706491/1000000)⟩, ⟨124, true, (706491/1000000)⟩, ⟨35, true, (141647/200000)⟩, ⟨367, true, (128881/1000000)⟩, ⟨67, true, (21677/200000)⟩, ⟨37, true, (11277/31250)⟩, ⟨157, true, (133659/1000000)⟩, ⟨478, true, (57741/500000)⟩, ⟨468, true, (143157/1000000)⟩, ⟨17, true, (195223/1000000)⟩, ⟨16, true, (61723/500000)⟩, ⟨378, true, (29167/200000)⟩, ⟨146, true, (388147/1000000)⟩, ⟨368, true, (28729/200000)⟩, ⟨289, true, (78289/200000)⟩, ⟨279, true, (62449/200000)⟩, ⟨28, true, (9219/31250)⟩, ⟨89, true, (3811/15625)⟩, ⟨127, false, (315717/500000)⟩, ⟨158, false, (19075148733/25000000000)⟩, ⟨135, false, (431153/500000)⟩, ⟨134, false, (433576590873/500000000000)⟩, ⟨128, false, (8333727293/10000000000)⟩, ⟨259, false, (183319/250000)⟩, ⟨249, false, (87097/100000)⟩, ⟨124, false, (87179696009/100000000000)⟩, ⟨58, false, (823406913711/1000000000000)⟩, ⟨14, false, (710603/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (793141651/1000000000)⟩, ⟨38, false, (138664284717/250000000000)⟩, ⟨35, false, (431153/500000)⟩, ⟨34, false, (405722914763/500000000000)⟩, ⟨28, false, (10615673139/20000000000)⟩, ⟨27, false, (21168603137/40000000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (132846218919/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (111026794767/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (68847/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 26, 27, 28, 29, 30, 31, 33, 35, 36, 39, 40, 42, 51, 52, 54, 55, 57, 59, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 13, [20, 59, 0, 62, 43], ⟨149, true, (103039/1000000)⟩⟩, ⟨.polynomial 64, [76, 19, 11, 85, 17, 82, 52], ⟨268, true, (109259/1000000)⟩⟩, ⟨.polynomial 17, [23, 80, 13, 84, 5, 32, 44], ⟨46, true, (6489/50000)⟩⟩, ⟨.polynomial 65, [14, 28, 7, 83, 72, 32, 44], ⟨78, true, (87217/500000)⟩⟩, ⟨.polynomial 21, [76, 41, 39, 82, 75, 0, 57], ⟨679, true, (128007/1000000)⟩⟩, ⟨.polynomial 78, [70, 76, 37, 20, 17, 5, 49], ⟨156, true, (14883/62500)⟩⟩, ⟨.polynomial 76, [42, 5, 40, 23, 14, 17, 51], ⟨89, true, (3087/12500)⟩⟩, ⟨.polynomial 26, [29, 34, 12, 87, 25, 71, 53], ⟨347, true, (76023/500000)⟩⟩]
def state41 : List Endpoint := [⟨347, true, (76023/500000)⟩, ⟨89, true, (3087/12500)⟩, ⟨156, true, (14883/62500)⟩, ⟨679, true, (128007/1000000)⟩, ⟨78, true, (87217/500000)⟩, ⟨46, true, (6489/50000)⟩, ⟨268, true, (109259/1000000)⟩, ⟨149, true, (103039/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 27, [30, 64, 13, 37, 26, 34, 54], ⟨137, true, (20751/125000)⟩⟩, ⟨.polynomial 29, [77, 87, 18, 42, 28, 19, 60], ⟨168, true, (39503/200000)⟩⟩, ⟨.polynomial 72, [9, 8, 10, 38, 30, 0, 55], ⟨689, true, (190373/1000000)⟩⟩, ⟨.polynomial 66, [93, 89, 9], ⟨28, true, (295259/1000000)⟩⟩, ⟨.polynomial 34, [13, 8, 69], ⟨58, true, (419071/1000000)⟩⟩, ⟨.polynomial 35, [19, 87, 80], ⟨235, true, (336327/1000000)⟩⟩, ⟨.polynomial 36, [16, 88, 78], ⟨245, true, (10219/31250)⟩⟩, ⟨.polynomial 39, [88, 13, 5], ⟨128, true, (199887/500000)⟩⟩]
def state42 : List Endpoint := [⟨128, true, (199887/500000)⟩, ⟨245, true, (10219/31250)⟩, ⟨235, true, (336327/1000000)⟩, ⟨58, true, (419071/1000000)⟩, ⟨28, true, (295259/1000000)⟩, ⟨689, true, (190373/1000000)⟩, ⟨168, true, (39503/200000)⟩, ⟨137, true, (20751/125000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 40, [88, 87, 11], ⟨279, true, (314007/1000000)⟩⟩, ⟨.polynomial 74, [15, 88, 6], ⟨289, true, (49079/125000)⟩⟩, ⟨.polynomial 67, [33, 73], ⟨59, true, (137573/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [73, 91, 43, 101, 37, 95, 50], ⟨368, true, (14387/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [73, 18, 98, 102, 37, 41, 31], ⟨146, true, (194429/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [74, 19, 99, 103, 50, 35, 77], ⟨167, true, (157771/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [73, 89, 23, 47, 106, 8], ⟨237, true, (75389/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [73, 3, 101, 104, 45, 10], ⟨56, true, (23627/125000)⟩⟩]
def state43 : List Endpoint := [⟨56, true, (23627/125000)⟩, ⟨237, true, (75389/500000)⟩, ⟨167, true, (157771/1000000)⟩, ⟨146, true, (194429/500000)⟩, ⟨368, true, (14387/100000)⟩, ⟨59, true, (137573/1000000)⟩, ⟨289, true, (49079/125000)⟩, ⟨279, true, (314007/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [74, 4, 102, 105, 75, 29], ⟨356, false, (11003/20000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [75, 5, 103, 106, 105, 17, 52], ⟨467, true, (106669/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [74, 90, 27, 106, 104, 54, 36], ⟨678, true, (134687/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [74, 88, 56, 107, 15, 30, 11], ⟨278, true, (177161/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [75, 89, 57, 108, 46, 97, 32], ⟨378, true, (36503/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [74, 8, 102, 36, 49, 28], ⟨469, true, (41327/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [75, 9, 103, 37, 45, 92, 89], ⟨569, true, (240031/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [75, 1, 102, 38, 114, 48, 110], ⟨16, true, (4951/40000)⟩⟩]
def state44 : List Endpoint := [⟨16, true, (4951/40000)⟩, ⟨569, true, (240031/1000000)⟩, ⟨469, true, (41327/125000)⟩, ⟨378, true, (36503/250000)⟩, ⟨278, true, (177161/1000000)⟩, ⟨678, true, (134687/1000000)⟩, ⟨467, true, (106669/1000000)⟩, ⟨356, false, (11003/20000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨16, true, (4951/40000)⟩, ⟨569, true, (240031/1000000)⟩, ⟨378, true, (36503/250000)⟩, ⟨278, true, (177161/1000000)⟩, ⟨678, true, (134687/1000000)⟩, ⟨467, true, (106669/1000000)⟩, ⟨356, false, (11003/20000)⟩, ⟨56, true, (23627/125000)⟩, ⟨237, true, (75389/500000)⟩, ⟨167, true, (157771/1000000)⟩, ⟨146, true, (194429/500000)⟩, ⟨368, true, (14387/100000)⟩, ⟨59, true, (137573/1000000)⟩, ⟨289, true, (49079/125000)⟩, ⟨279, true, (314007/1000000)⟩, ⟨245, true, (10219/31250)⟩, ⟨28, true, (295259/1000000)⟩, ⟨137, true, (20751/125000)⟩, ⟨89, true, (3087/12500)⟩, ⟨156, true, (14883/62500)⟩, ⟨78, true, (87217/500000)⟩, ⟨46, true, (6489/50000)⟩, ⟨149, true, (103039/1000000)⟩, ⟨129, true, (13243/125000)⟩, ⟨247, true, (8813/62500)⟩, ⟨248, true, (116761/1000000)⟩, ⟨148, true, (150741/500000)⟩, ⟨356, true, (314881/1000000)⟩, ⟨14, true, (381223/1000000)⟩, ⟨38, true, (65929/200000)⟩, ⟨13, true, (154723/500000)⟩, ⟨249, true, (706491/1000000)⟩, ⟨124, true, (706491/1000000)⟩, ⟨35, true, (141647/200000)⟩, ⟨367, true, (128881/1000000)⟩, ⟨157, true, (133659/1000000)⟩, ⟨478, true, (57741/500000)⟩, ⟨127, false, (315717/500000)⟩, ⟨158, false, (19075148733/25000000000)⟩, ⟨135, false, (431153/500000)⟩, ⟨134, false, (433576590873/500000000000)⟩, ⟨128, false, (8333727293/10000000000)⟩, ⟨259, false, (183319/250000)⟩, ⟨249, false, (87097/100000)⟩, ⟨124, false, (87179696009/100000000000)⟩, ⟨58, false, (823406913711/1000000000000)⟩, ⟨14, false, (710603/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (793141651/1000000000)⟩, ⟨38, false, (138664284717/250000000000)⟩, ⟨35, false, (431153/500000)⟩, ⟨34, false, (405722914763/500000000000)⟩, ⟨28, false, (10615673139/20000000000)⟩, ⟨27, false, (21168603137/40000000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (132846218919/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (111026794767/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (68847/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 23, 25, 26, 28, 29, 31, 32, 34, 35, 43, 45, 49, 50, 51, 52, 53, 54, 55, 58, 59, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [43, 59, 14, 24, 82, 28, 78], ⟨17, true, (196911/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [43, 2, 71, 75, 16, 32], ⟨246, true, (32769/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [44, 3, 72, 76, 46, 66, 24], ⟨146, false, (77593/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [40, 12, 74, 75, 28, 29, 39], ⟨468, true, (35799/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [43, 39, 21, 70, 72, 66, 30], ⟨478, true, (28871/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [11, 62, 39, 71, 38, 12], ⟨57, true, (6067/40000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [12, 63, 40, 72, 73, 25], ⟨157, true, (8381/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 16, 12, 67, 39, 5], ⟨247, true, (141041/1000000)⟩⟩]
def state45 : List Endpoint := [⟨247, true, (141041/1000000)⟩, ⟨157, true, (8381/62500)⟩, ⟨57, true, (6067/40000)⟩, ⟨478, true, (28871/250000)⟩, ⟨468, true, (35799/250000)⟩, ⟨146, false, (77593/125000)⟩, ⟨246, true, (32769/250000)⟩, ⟨17, true, (196911/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [46, 63, 64, 1, 41, 38, 37], ⟨37, true, (180801/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [47, 64, 65, 2, 16, 9, 86], ⟨67, true, (54227/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [48, 65, 66, 3, 37, 75, 21], ⟨367, true, (16123/125000)⟩⟩, ⟨.polynomial 45, [1, 68], ⟨35, true, (44269/62500)⟩⟩, ⟨.polynomial 46, [83, 17], ⟨124, true, (706519/1000000)⟩⟩, ⟨.polynomial 47, [84, 18], ⟨249, true, (706519/1000000)⟩⟩, ⟨.polynomial 48, [95, 35, 12], ⟨24, true, (5529/15625)⟩⟩, ⟨.polynomial 50, [95, 15, 80], ⟨13, true, (12391/40000)⟩⟩]
def state46 : List Endpoint := [⟨13, true, (12391/40000)⟩, ⟨24, true, (5529/15625)⟩, ⟨249, true, (706519/1000000)⟩, ⟨124, true, (706519/1000000)⟩, ⟨35, true, (44269/62500)⟩, ⟨367, true, (16123/125000)⟩, ⟨67, true, (54227/500000)⟩, ⟨37, true, (180801/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 51, [96, 93, 27], ⟨38, true, (32987/100000)⟩⟩, ⟨.polynomial 52, [96, 16, 77], ⟨14, true, (382911/1000000)⟩⟩, ⟨.polynomial 68, [12, 38, 74], ⟨58, true, (419109/1000000)⟩⟩, ⟨.polynomial 53, [27, 92, 85], ⟨235, true, (168389/500000)⟩⟩, ⟨.polynomial 54, [12, 93, 83], ⟨245, true, (327041/1000000)⟩⟩, ⟨.polynomial 55, [94, 24, 77], ⟨258, true, (363161/1000000)⟩⟩, ⟨.polynomial 56, [96, 92, 23], ⟨259, true, (426031/1000000)⟩⟩, ⟨.polynomial 57, [95, 94, 32], ⟨127, true, (343771/1000000)⟩⟩]
def state47 : List Endpoint := [⟨127, true, (343771/1000000)⟩, ⟨259, true, (426031/1000000)⟩, ⟨258, true, (363161/1000000)⟩, ⟨245, true, (327041/1000000)⟩, ⟨235, true, (168389/500000)⟩, ⟨58, true, (419109/1000000)⟩, ⟨14, true, (382911/1000000)⟩, ⟨38, true, (32987/100000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 59, [90, 13, 81], ⟨356, true, (39373/125000)⟩⟩, ⟨.polynomial 77, [88, 30, 82], ⟨456, true, (292669/1000000)⟩⟩, ⟨.polynomial 60, [86, 21, 81], ⟨148, true, (75371/250000)⟩⟩, ⟨.polynomial 62, [84, 83, 31], ⟨568, true, (320687/1000000)⟩⟩, ⟨.polynomial 69, [16, 106, 12, 40, 76], ⟨15, true, (136783/1000000)⟩⟩, ⟨.polynomial 0, [17, 106, 109, 10, 78], ⟨56, true, (94517/500000)⟩⟩, ⟨.polynomial 75, [15, 53, 112, 16, 74], ⟨29, true, (11837/100000)⟩⟩, ⟨.polynomial 1, [107, 56, 106, 18, 72], ⟨234, true, (117933/1000000)⟩⟩]
def state48 : List Endpoint := [⟨234, true, (117933/1000000)⟩, ⟨29, true, (11837/100000)⟩, ⟨56, true, (94517/500000)⟩, ⟨15, true, (136783/1000000)⟩, ⟨568, true, (320687/1000000)⟩, ⟨148, true, (75371/250000)⟩, ⟨456, true, (292669/1000000)⟩, ⟨356, true, (39373/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 2, [11, 102, 18, 106, 74], ⟨246, true, (32771/250000)⟩⟩, ⟨.polynomial 70, [116, 99, 24, 13, 83], ⟨237, true, (30251/200000)⟩⟩, ⟨.polynomial 3, [22, 102, 17, 103, 85], ⟨358, true, (68577/500000)⟩⟩, ⟨.polynomial 4, [19, 0, 18, 102, 85], ⟨138, true, (130817/500000)⟩⟩, ⟨.polynomial 6, [4, 9, 23, 104, 76], ⟨248, true, (58387/500000)⟩⟩, ⟨.polynomial 71, [24, 42, 4, 97, 34], ⟨247, true, (141047/1000000)⟩⟩, ⟨.polynomial 7, [26, 95, 8, 104, 44], ⟨57, true, (15169/100000)⟩⟩, ⟨.polynomial 9, [121, 61, 117, 26, 85], ⟨129, true, (2119/20000)⟩⟩]
def state49 : List Endpoint := [⟨129, true, (2119/20000)⟩, ⟨57, true, (15169/100000)⟩, ⟨247, true, (141047/1000000)⟩, ⟨248, true, (58387/500000)⟩, ⟨138, true, (130817/500000)⟩, ⟨358, true, (68577/500000)⟩, ⟨237, true, (30251/200000)⟩, ⟨246, true, (32771/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨129, true, (2119/20000)⟩, ⟨57, true, (15169/100000)⟩, ⟨247, true, (141047/1000000)⟩, ⟨248, true, (58387/500000)⟩, ⟨138, true, (130817/500000)⟩, ⟨358, true, (68577/500000)⟩, ⟨237, true, (30251/200000)⟩, ⟨246, true, (32771/250000)⟩, ⟨29, true, (11837/100000)⟩, ⟨15, true, (136783/1000000)⟩, ⟨568, true, (320687/1000000)⟩, ⟨148, true, (75371/250000)⟩, ⟨456, true, (292669/1000000)⟩, ⟨356, true, (39373/125000)⟩, ⟨127, true, (343771/1000000)⟩, ⟨259, true, (426031/1000000)⟩, ⟨258, true, (363161/1000000)⟩, ⟨14, true, (382911/1000000)⟩, ⟨38, true, (32987/100000)⟩, ⟨13, true, (12391/40000)⟩, ⟨249, true, (706519/1000000)⟩, ⟨124, true, (706519/1000000)⟩, ⟨35, true, (44269/62500)⟩, ⟨367, true, (16123/125000)⟩, ⟨67, true, (54227/500000)⟩, ⟨37, true, (180801/500000)⟩, ⟨157, true, (8381/62500)⟩, ⟨478, true, (28871/250000)⟩, ⟨468, true, (35799/250000)⟩, ⟨17, true, (196911/1000000)⟩, ⟨16, true, (4951/40000)⟩, ⟨378, true, (36503/250000)⟩, ⟨146, true, (194429/500000)⟩, ⟨368, true, (14387/100000)⟩, ⟨289, true, (49079/125000)⟩, ⟨279, true, (314007/1000000)⟩, ⟨28, true, (295259/1000000)⟩, ⟨89, true, (3087/12500)⟩, ⟨127, false, (315717/500000)⟩, ⟨158, false, (19075148733/25000000000)⟩, ⟨135, false, (431153/500000)⟩, ⟨134, false, (433576590873/500000000000)⟩, ⟨128, false, (8333727293/10000000000)⟩, ⟨259, false, (183319/250000)⟩, ⟨249, false, (87097/100000)⟩, ⟨124, false, (87179696009/100000000000)⟩, ⟨58, false, (823406913711/1000000000000)⟩, ⟨14, false, (710603/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (793141651/1000000000)⟩, ⟨38, false, (138664284717/250000000000)⟩, ⟨35, false, (431153/500000)⟩, ⟨34, false, (405722914763/500000000000)⟩, ⟨28, false, (10615673139/20000000000)⟩, ⟨27, false, (21168603137/40000000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (132846218919/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (111026794767/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (68847/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 26, 27, 28, 29, 30, 31, 33, 35, 36, 39, 40, 42, 50, 51, 53, 54, 56, 58, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 13, [20, 59, 0, 62, 43], ⟨149, true, (103043/1000000)⟩⟩, ⟨.polynomial 64, [76, 19, 11, 85, 17, 82, 52], ⟨268, true, (109329/1000000)⟩⟩, ⟨.polynomial 17, [23, 80, 13, 84, 5, 32, 44], ⟨46, true, (129831/1000000)⟩⟩, ⟨.polynomial 65, [14, 28, 7, 83, 72, 32, 44], ⟨78, true, (10931/62500)⟩⟩, ⟨.polynomial 21, [76, 41, 39, 82, 75, 0, 57], ⟨679, true, (32233/250000)⟩⟩, ⟨.polynomial 78, [70, 76, 37, 20, 17, 5, 49], ⟨156, true, (47999/200000)⟩⟩, ⟨.polynomial 76, [42, 5, 40, 23, 14, 17, 51], ⟨89, true, (49657/200000)⟩⟩, ⟨.polynomial 26, [29, 34, 12, 87, 25, 71, 53], ⟨347, true, (19011/125000)⟩⟩]
def state50 : List Endpoint := [⟨347, true, (19011/125000)⟩, ⟨89, true, (49657/200000)⟩, ⟨156, true, (47999/200000)⟩, ⟨679, true, (32233/250000)⟩, ⟨78, true, (10931/62500)⟩, ⟨46, true, (129831/1000000)⟩, ⟨268, true, (109329/1000000)⟩, ⟨149, true, (103043/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 27, [30, 64, 13, 37, 26, 34, 54], ⟨137, true, (166519/1000000)⟩⟩, ⟨.polynomial 29, [77, 87, 18, 42, 28, 19, 60], ⟨168, true, (24737/125000)⟩⟩, ⟨.polynomial 72, [9, 8, 10, 38, 30, 0, 55], ⟨689, true, (190703/1000000)⟩⟩, ⟨.polynomial 66, [93, 89, 9], ⟨28, true, (295329/1000000)⟩⟩, ⟨.polynomial 34, [13, 8, 69], ⟨58, true, (209793/500000)⟩⟩, ⟨.polynomial 35, [19, 87, 80], ⟨235, true, (67451/200000)⟩⟩, ⟨.polynomial 36, [16, 88, 78], ⟨245, true, (327047/1000000)⟩⟩, ⟨.polynomial 39, [88, 13, 5], ⟨128, true, (16009/40000)⟩⟩]
def state51 : List Endpoint := [⟨128, true, (16009/40000)⟩, ⟨245, true, (327047/1000000)⟩, ⟨235, true, (67451/200000)⟩, ⟨58, true, (209793/500000)⟩, ⟨28, true, (295329/1000000)⟩, ⟨689, true, (190703/1000000)⟩, ⟨168, true, (24737/125000)⟩, ⟨137, true, (166519/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 40, [88, 87, 11], ⟨279, true, (78733/250000)⟩⟩, ⟨.polynomial 74, [15, 88, 6], ⟨289, true, (49129/125000)⟩⟩, ⟨.polynomial 67, [33, 73], ⟨59, true, (69339/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [73, 91, 43, 101, 37, 95, 50], ⟨368, true, (143941/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [73, 18, 98, 102, 37, 41, 31], ⟨146, true, (389223/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [74, 19, 99, 103, 50, 35, 77], ⟨167, true, (158341/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [73, 89, 23, 47, 106, 8], ⟨237, true, (30291/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [73, 3, 101, 104, 45, 10], ⟨56, true, (94557/500000)⟩⟩]
def state52 : List Endpoint := [⟨56, true, (94557/500000)⟩, ⟨237, true, (30291/200000)⟩, ⟨167, true, (158341/1000000)⟩, ⟨146, true, (389223/1000000)⟩, ⟨368, true, (143941/1000000)⟩, ⟨59, true, (69339/500000)⟩, ⟨289, true, (49129/125000)⟩, ⟨279, true, (78733/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [74, 4, 102, 105, 75, 29], ⟨356, false, (275071/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [75, 5, 103, 106, 105, 17, 52], ⟨467, true, (106677/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [74, 90, 27, 106, 104, 54, 36], ⟨678, true, (134723/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [74, 88, 56, 107, 15, 30, 11], ⟨278, true, (88619/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [75, 89, 57, 108, 46, 97, 32], ⟨378, true, (14607/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [74, 8, 102, 36, 49, 28], ⟨469, true, (165463/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [75, 9, 103, 37, 45, 92, 89], ⟨569, true, (48337/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [75, 1, 102, 38, 114, 48, 110], ⟨16, true, (24791/200000)⟩⟩]
def state53 : List Endpoint := [⟨16, true, (24791/200000)⟩, ⟨569, true, (48337/200000)⟩, ⟨469, true, (165463/500000)⟩, ⟨378, true, (14607/100000)⟩, ⟨278, true, (88619/500000)⟩, ⟨678, true, (134723/1000000)⟩, ⟨467, true, (106677/1000000)⟩, ⟨356, false, (275071/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨16, true, (24791/200000)⟩, ⟨569, true, (48337/200000)⟩, ⟨378, true, (14607/100000)⟩, ⟨278, true, (88619/500000)⟩, ⟨678, true, (134723/1000000)⟩, ⟨467, true, (106677/1000000)⟩, ⟨356, false, (275071/500000)⟩, ⟨56, true, (94557/500000)⟩, ⟨237, true, (30291/200000)⟩, ⟨167, true, (158341/1000000)⟩, ⟨146, true, (389223/1000000)⟩, ⟨368, true, (143941/1000000)⟩, ⟨59, true, (69339/500000)⟩, ⟨289, true, (49129/125000)⟩, ⟨279, true, (78733/250000)⟩, ⟨245, true, (327047/1000000)⟩, ⟨28, true, (295329/1000000)⟩, ⟨137, true, (166519/1000000)⟩, ⟨89, true, (49657/200000)⟩, ⟨156, true, (47999/200000)⟩, ⟨78, true, (10931/62500)⟩, ⟨46, true, (129831/1000000)⟩, ⟨149, true, (103043/1000000)⟩, ⟨129, true, (2119/20000)⟩, ⟨247, true, (141047/1000000)⟩, ⟨248, true, (58387/500000)⟩, ⟨148, true, (75371/250000)⟩, ⟨356, true, (39373/125000)⟩, ⟨14, true, (382911/1000000)⟩, ⟨38, true, (32987/100000)⟩, ⟨13, true, (12391/40000)⟩, ⟨249, true, (706519/1000000)⟩, ⟨124, true, (706519/1000000)⟩, ⟨35, true, (44269/62500)⟩, ⟨367, true, (16123/125000)⟩, ⟨157, true, (8381/62500)⟩, ⟨478, true, (28871/250000)⟩, ⟨127, false, (315717/500000)⟩, ⟨158, false, (19075148733/25000000000)⟩, ⟨135, false, (431153/500000)⟩, ⟨134, false, (433576590873/500000000000)⟩, ⟨128, false, (8333727293/10000000000)⟩, ⟨259, false, (183319/250000)⟩, ⟨249, false, (87097/100000)⟩, ⟨124, false, (87179696009/100000000000)⟩, ⟨58, false, (823406913711/1000000000000)⟩, ⟨14, false, (710603/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (793141651/1000000000)⟩, ⟨38, false, (138664284717/250000000000)⟩, ⟨35, false, (431153/500000)⟩, ⟨34, false, (405722914763/500000000000)⟩, ⟨28, false, (10615673139/20000000000)⟩, ⟨27, false, (21168603137/40000000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (132846218919/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (111026794767/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (68847/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 23, 25, 26, 28, 29, 31, 32, 34, 35, 43, 45, 49, 50, 51, 52, 53, 54, 55, 58, 59, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [43, 59, 14, 24, 82, 28, 78], ⟨17, true, (49457/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [43, 2, 71, 75, 16, 32], ⟨246, true, (26217/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [44, 3, 72, 76, 46, 66, 24], ⟨146, false, (620743/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [40, 12, 74, 75, 28, 29, 39], ⟨468, true, (71601/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [43, 39, 21, 70, 72, 66, 30], ⟨478, true, (23097/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [11, 62, 39, 71, 38, 12], ⟨57, true, (75853/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [12, 63, 40, 72, 73, 25], ⟨157, true, (67207/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 16, 12, 67, 39, 5], ⟨247, true, (141057/1000000)⟩⟩]
def state54 : List Endpoint := [⟨247, true, (141057/1000000)⟩, ⟨157, true, (67207/500000)⟩, ⟨57, true, (75853/500000)⟩, ⟨478, true, (23097/200000)⟩, ⟨468, true, (71601/500000)⟩, ⟨146, false, (620743/1000000)⟩, ⟨246, true, (26217/200000)⟩, ⟨17, true, (49457/250000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [46, 63, 64, 1, 41, 38, 37], ⟨37, true, (36189/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [47, 64, 65, 2, 16, 9, 86], ⟨67, true, (108487/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [48, 65, 66, 3, 37, 75, 21], ⟨367, true, (12903/100000)⟩⟩, ⟨.polynomial 45, [1, 68], ⟨35, true, (708337/1000000)⟩⟩, ⟨.polynomial 46, [83, 17], ⟨124, true, (706527/1000000)⟩⟩, ⟨.polynomial 47, [84, 18], ⟨249, true, (706527/1000000)⟩⟩, ⟨.polynomial 48, [95, 35, 12], ⟨24, true, (88479/250000)⟩⟩, ⟨.polynomial 50, [95, 15, 80], ⟨13, true, (61991/200000)⟩⟩]
def state55 : List Endpoint := [⟨13, true, (61991/200000)⟩, ⟨24, true, (88479/250000)⟩, ⟨249, true, (706527/1000000)⟩, ⟨124, true, (706527/1000000)⟩, ⟨35, true, (708337/1000000)⟩, ⟨367, true, (12903/100000)⟩, ⟨67, true, (108487/1000000)⟩, ⟨37, true, (36189/100000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 51, [96, 93, 27], ⟨38, true, (329941/1000000)⟩⟩, ⟨.polynomial 52, [96, 16, 77], ⟨14, true, (95957/250000)⟩⟩, ⟨.polynomial 68, [12, 38, 74], ⟨58, true, (209801/500000)⟩⟩, ⟨.polynomial 53, [27, 92, 85], ⟨235, true, (67491/200000)⟩⟩, ⟨.polynomial 54, [12, 93, 83], ⟨245, true, (327057/1000000)⟩⟩, ⟨.polynomial 55, [94, 24, 77], ⟨258, true, (181619/500000)⟩⟩, ⟨.polynomial 56, [96, 92, 23], ⟨259, true, (85537/200000)⟩⟩, ⟨.polynomial 57, [95, 94, 32], ⟨127, true, (344341/1000000)⟩⟩]
def state56 : List Endpoint := [⟨127, true, (344341/1000000)⟩, ⟨259, true, (85537/200000)⟩, ⟨258, true, (181619/500000)⟩, ⟨245, true, (327057/1000000)⟩, ⟨235, true, (67491/200000)⟩, ⟨58, true, (209801/500000)⟩, ⟨14, true, (95957/250000)⟩, ⟨38, true, (329941/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 59, [90, 13, 81], ⟨356, true, (31503/100000)⟩⟩, ⟨.polynomial 77, [88, 30, 82], ⟨456, true, (292677/1000000)⟩⟩, ⟨.polynomial 60, [86, 21, 81], ⟨148, true, (60297/200000)⟩⟩, ⟨.polynomial 62, [84, 83, 31], ⟨568, true, (320723/1000000)⟩⟩, ⟨.polynomial 69, [16, 106, 12, 40, 76], ⟨15, true, (549/4000)⟩⟩, ⟨.polynomial 0, [17, 106, 109, 10, 78], ⟨56, true, (94561/500000)⟩⟩, ⟨.polynomial 75, [15, 53, 112, 16, 74], ⟨29, true, (118381/1000000)⟩⟩, ⟨.polynomial 1, [107, 56, 106, 18, 72], ⟨234, true, (58969/500000)⟩⟩]
def state57 : List Endpoint := [⟨234, true, (58969/500000)⟩, ⟨29, true, (118381/1000000)⟩, ⟨56, true, (94561/500000)⟩, ⟨15, true, (549/4000)⟩, ⟨568, true, (320723/1000000)⟩, ⟨148, true, (60297/200000)⟩, ⟨456, true, (292677/1000000)⟩, ⟨356, true, (31503/100000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨234, true, (58969/500000)⟩, ⟨29, true, (118381/1000000)⟩, ⟨56, true, (94561/500000)⟩, ⟨15, true, (549/4000)⟩, ⟨568, true, (320723/1000000)⟩, ⟨148, true, (60297/200000)⟩, ⟨456, true, (292677/1000000)⟩, ⟨356, true, (31503/100000)⟩, ⟨127, true, (344341/1000000)⟩, ⟨259, true, (85537/200000)⟩, ⟨258, true, (181619/500000)⟩, ⟨245, true, (327057/1000000)⟩, ⟨235, true, (67491/200000)⟩, ⟨14, true, (95957/250000)⟩, ⟨38, true, (329941/1000000)⟩, ⟨13, true, (61991/200000)⟩, ⟨249, true, (706527/1000000)⟩, ⟨124, true, (706527/1000000)⟩, ⟨35, true, (708337/1000000)⟩, ⟨367, true, (12903/100000)⟩, ⟨67, true, (108487/1000000)⟩, ⟨37, true, (36189/100000)⟩, ⟨478, true, (23097/200000)⟩, ⟨468, true, (71601/500000)⟩, ⟨146, false, (620743/1000000)⟩, ⟨17, true, (49457/250000)⟩, ⟨16, true, (24791/200000)⟩, ⟨378, true, (14607/100000)⟩, ⟨467, true, (106677/1000000)⟩, ⟨356, false, (275071/500000)⟩, ⟨146, true, (389223/1000000)⟩, ⟨368, true, (143941/1000000)⟩, ⟨289, true, (49129/125000)⟩, ⟨279, true, (78733/250000)⟩, ⟨28, true, (295329/1000000)⟩, ⟨89, true, (49657/200000)⟩, ⟨149, true, (103043/1000000)⟩, ⟨127, false, (315717/500000)⟩, ⟨158, false, (19075148733/25000000000)⟩, ⟨134, false, (433576590873/500000000000)⟩, ⟨128, false, (8333727293/10000000000)⟩, ⟨259, false, (183319/250000)⟩, ⟨249, false, (87097/100000)⟩, ⟨124, false, (87179696009/100000000000)⟩, ⟨58, false, (823406913711/1000000000000)⟩, ⟨14, false, (710603/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (793141651/1000000000)⟩, ⟨38, false, (138664284717/250000000000)⟩, ⟨35, false, (431153/500000)⟩, ⟨34, false, (405722914763/500000000000)⟩, ⟨28, false, (10615673139/20000000000)⟩, ⟨27, false, (21168603137/40000000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (132846218919/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (111026794767/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (68847/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 21, 22, 23, 27, 28, 29, 31, 32, 34, 37, 38, 42, 43, 45, 46, 48, 50, 54, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 2, [11, 68, 16, 72, 41], ⟨246, true, (131087/1000000)⟩⟩, ⟨.polynomial 70, [82, 65, 22, 13, 50], ⟨237, true, (37913/250000)⟩⟩, ⟨.polynomial 3, [20, 68, 16, 69, 52], ⟨358, true, (13717/100000)⟩⟩, ⟨.polynomial 4, [18, 0, 17, 68, 52], ⟨138, true, (130857/500000)⟩⟩, ⟨.polynomial 6, [4, 9, 21, 70, 43], ⟨248, true, (116777/1000000)⟩⟩, ⟨.polynomial 71, [22, 33, 4, 64, 29], ⟨247, true, (70529/500000)⟩⟩, ⟨.polynomial 7, [24, 62, 8, 70, 35], ⟨57, true, (4741/31250)⟩⟩, ⟨.polynomial 9, [87, 43, 83, 24, 52], ⟨129, true, (3311/31250)⟩⟩]
def state58 : List Endpoint := [⟨129, true, (3311/31250)⟩, ⟨57, true, (4741/31250)⟩, ⟨247, true, (70529/500000)⟩, ⟨248, true, (116777/1000000)⟩, ⟨138, true, (130857/500000)⟩, ⟨358, true, (13717/100000)⟩, ⟨237, true, (37913/250000)⟩, ⟨246, true, (131087/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 13, [24, 65, 0, 68, 49], ⟨149, true, (20609/200000)⟩⟩, ⟨.polynomial 64, [81, 23, 13, 90, 19, 87, 58], ⟨268, true, (109349/1000000)⟩⟩, ⟨.polynomial 17, [27, 85, 15, 89, 5, 36, 50], ⟨46, true, (64929/500000)⟩⟩, ⟨.polynomial 65, [16, 32, 7, 88, 77, 36, 50], ⟨78, true, (175103/1000000)⟩⟩, ⟨.polynomial 21, [81, 47, 45, 87, 80, 0, 63], ⟨679, true, (64681/500000)⟩⟩, ⟨.polynomial 78, [75, 81, 43, 22, 19, 5, 55], ⟨156, true, (120457/500000)⟩⟩, ⟨.polynomial 76, [48, 5, 46, 27, 15, 19, 57], ⟨89, true, (248887/1000000)⟩⟩, ⟨.polynomial 26, [33, 37, 12, 92, 29, 76, 59], ⟨347, true, (19013/125000)⟩⟩]
def state59 : List Endpoint := [⟨347, true, (19013/125000)⟩, ⟨89, true, (248887/1000000)⟩, ⟨156, true, (120457/500000)⟩, ⟨679, true, (64681/500000)⟩, ⟨78, true, (175103/1000000)⟩, ⟨46, true, (64929/500000)⟩, ⟨268, true, (109349/1000000)⟩, ⟨149, true, (20609/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 29, [81, 91, 19, 47, 31, 20, 65], ⟨168, true, (39613/200000)⟩⟩, ⟨.polynomial 72, [8, 7, 9, 40, 33, 0, 60], ⟨689, true, (38169/200000)⟩⟩, ⟨.polynomial 30, [97, 7, 17], ⟨24, true, (70789/200000)⟩⟩, ⟨.polynomial 66, [98, 94, 9], ⟨28, true, (295349/1000000)⟩⟩, ⟨.polynomial 34, [13, 8, 75], ⟨58, true, (83963/200000)⟩⟩, ⟨.polynomial 35, [19, 92, 85], ⟨235, true, (84413/250000)⟩⟩, ⟨.polynomial 39, [92, 12, 5], ⟨128, true, (200207/500000)⟩⟩, ⟨.polynomial 40, [92, 91, 10], ⟨279, true, (157681/500000)⟩⟩]
def state60 : List Endpoint := [⟨279, true, (157681/500000)⟩, ⟨128, true, (200207/500000)⟩, ⟨235, true, (84413/250000)⟩, ⟨58, true, (83963/200000)⟩, ⟨28, true, (295349/1000000)⟩, ⟨24, true, (70789/200000)⟩, ⟨689, true, (38169/200000)⟩, ⟨168, true, (39613/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 74, [14, 92, 6], ⟨289, true, (196597/500000)⟩⟩, ⟨.polynomial 67, [34, 78], ⟨59, true, (139217/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [78, 95, 46, 105, 40, 99, 53], ⟨368, true, (35991/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [78, 17, 102, 106, 40, 44, 32], ⟨146, true, (389417/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [79, 18, 103, 107, 53, 36, 82], ⟨167, true, (79317/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [78, 93, 22, 50, 110, 7], ⟨237, true, (75867/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [78, 3, 105, 108, 48, 9], ⟨56, true, (94579/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [79, 4, 106, 109, 80, 28], ⟨356, false, (550139/1000000)⟩⟩]
def state61 : List Endpoint := [⟨356, false, (550139/1000000)⟩, ⟨56, true, (94579/500000)⟩, ⟨237, true, (75867/500000)⟩, ⟨167, true, (79317/500000)⟩, ⟨146, true, (389417/1000000)⟩, ⟨368, true, (35991/250000)⟩, ⟨59, true, (139217/1000000)⟩, ⟨289, true, (196597/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨356, false, (550139/1000000)⟩, ⟨56, true, (94579/500000)⟩, ⟨237, true, (75867/500000)⟩, ⟨167, true, (79317/500000)⟩, ⟨146, true, (389417/1000000)⟩, ⟨368, true, (35991/250000)⟩, ⟨59, true, (139217/1000000)⟩, ⟨289, true, (196597/500000)⟩, ⟨279, true, (157681/500000)⟩, ⟨128, true, (200207/500000)⟩, ⟨28, true, (295349/1000000)⟩, ⟨24, true, (70789/200000)⟩, ⟨347, true, (19013/125000)⟩, ⟨89, true, (248887/1000000)⟩, ⟨156, true, (120457/500000)⟩, ⟨78, true, (175103/1000000)⟩, ⟨149, true, (20609/200000)⟩, ⟨129, true, (3311/31250)⟩, ⟨57, true, (4741/31250)⟩, ⟨247, true, (70529/500000)⟩, ⟨248, true, (116777/1000000)⟩, ⟨138, true, (130857/500000)⟩, ⟨246, true, (131087/1000000)⟩, ⟨568, true, (320723/1000000)⟩, ⟨148, true, (60297/200000)⟩, ⟨356, true, (31503/100000)⟩, ⟨259, true, (85537/200000)⟩, ⟨14, true, (95957/250000)⟩, ⟨38, true, (329941/1000000)⟩, ⟨13, true, (61991/200000)⟩, ⟨249, true, (706527/1000000)⟩, ⟨124, true, (706527/1000000)⟩, ⟨35, true, (708337/1000000)⟩, ⟨367, true, (12903/100000)⟩, ⟨478, true, (23097/200000)⟩, ⟨468, true, (71601/500000)⟩, ⟨146, false, (620743/1000000)⟩, ⟨17, true, (49457/250000)⟩, ⟨127, false, (315717/500000)⟩, ⟨158, false, (19075148733/25000000000)⟩, ⟨134, false, (433576590873/500000000000)⟩, ⟨128, false, (8333727293/10000000000)⟩, ⟨259, false, (183319/250000)⟩, ⟨249, false, (87097/100000)⟩, ⟨124, false, (87179696009/100000000000)⟩, ⟨58, false, (823406913711/1000000000000)⟩, ⟨14, false, (710603/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (793141651/1000000000)⟩, ⟨38, false, (138664284717/250000000000)⟩, ⟨35, false, (431153/500000)⟩, ⟨34, false, (405722914763/500000000000)⟩, ⟨28, false, (10615673139/20000000000)⟩, ⟨27, false, (21168603137/40000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (132846218919/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (111026794767/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (68847/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 16, 17, 18, 20, 23, 24, 25, 26, 27, 28, 31, 36, 37, 39, 41, 45, 46, 47, 48, 49, 50, 51, 54, 55, 56, 57, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [49, 5, 75, 78, 77, 12, 34], ⟨467, true, (2667/25000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [48, 62, 19, 78, 76, 36, 24], ⟨678, true, (134731/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [48, 61, 39, 79, 12, 22, 11], ⟨278, true, (44317/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [49, 62, 40, 80, 31, 69, 24], ⟨378, true, (14609/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [48, 8, 74, 26, 34, 20], ⟨469, true, (331087/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [49, 9, 75, 27, 31, 65, 62], ⟨569, true, (121249/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [49, 1, 74, 28, 86, 33, 82], ⟨16, true, (124053/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [50, 65, 15, 26, 87, 34, 83], ⟨17, true, (198303/1000000)⟩⟩]
def state62 : List Endpoint := [⟨17, true, (198303/1000000)⟩, ⟨16, true, (124053/1000000)⟩, ⟨569, true, (121249/500000)⟩, ⟨469, true, (331087/1000000)⟩, ⟨378, true, (14609/100000)⟩, ⟨278, true, (44317/250000)⟩, ⟨678, true, (134731/1000000)⟩, ⟨467, true, (2667/25000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [46, 11, 77, 78, 28, 32, 42], ⟨468, true, (35801/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [9, 65, 42, 73, 41, 10], ⟨57, true, (151719/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [10, 66, 43, 74, 75, 24], ⟨157, true, (13457/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [47, 14, 10, 70, 42, 33], ⟨247, true, (70531/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [51, 66, 67, 1, 44, 41, 40], ⟨37, true, (362037/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [52, 67, 68, 2, 14, 6, 88], ⟨67, true, (21701/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [53, 68, 69, 3, 39, 77, 19], ⟨367, true, (2581/20000)⟩⟩, ⟨.polynomial 45, [1, 71], ⟨35, true, (141671/200000)⟩⟩]
def state63 : List Endpoint := [⟨35, true, (141671/200000)⟩, ⟨367, true, (2581/20000)⟩, ⟨67, true, (21701/200000)⟩, ⟨37, true, (362037/1000000)⟩, ⟨247, true, (70531/500000)⟩, ⟨157, true, (13457/100000)⟩, ⟨57, true, (151719/1000000)⟩, ⟨468, true, (35801/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 46, [85, 15], ⟨124, true, (70653/100000)⟩⟩, ⟨.polynomial 47, [86, 16], ⟨249, true, (70653/100000)⟩⟩, ⟨.polynomial 50, [96, 11, 81], ⟨13, true, (310053/1000000)⟩⟩, ⟨.polynomial 51, [97, 94, 24], ⟨38, true, (82491/250000)⟩⟩, ⟨.polynomial 52, [97, 12, 79], ⟨14, true, (384303/1000000)⟩⟩, ⟨.polynomial 68, [11, 36, 76], ⟨58, true, (209911/500000)⟩⟩, ⟨.polynomial 53, [24, 93, 86], ⟨235, true, (168867/500000)⟩⟩, ⟨.polynomial 54, [11, 94, 84], ⟨245, true, (163531/500000)⟩⟩]
def state64 : List Endpoint := [⟨245, true, (163531/500000)⟩, ⟨235, true, (168867/500000)⟩, ⟨58, true, (209911/500000)⟩, ⟨14, true, (384303/1000000)⟩, ⟨38, true, (82491/250000)⟩, ⟨13, true, (310053/1000000)⟩, ⟨249, true, (70653/100000)⟩, ⟨124, true, (70653/100000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 55, [95, 21, 79], ⟨258, true, (90817/250000)⟩⟩, ⟨.polynomial 56, [97, 93, 19], ⟨259, true, (214249/500000)⟩⟩, ⟨.polynomial 59, [90, 11, 82], ⟨356, true, (6301/20000)⟩⟩, ⟨.polynomial 77, [88, 26, 83], ⟨456, true, (7317/25000)⟩⟩, ⟨.polynomial 62, [84, 83, 26], ⟨568, true, (320731/1000000)⟩⟩, ⟨.polynomial 69, [13, 105, 10, 35, 77], ⟨15, true, (3437/25000)⟩⟩, ⟨.polynomial 0, [14, 105, 108, 8, 79], ⟨56, true, (94581/500000)⟩⟩, ⟨.polynomial 75, [42, 48, 111, 13, 75], ⟨29, true, (23677/200000)⟩⟩]
def state65 : List Endpoint := [⟨29, true, (23677/200000)⟩, ⟨56, true, (94581/500000)⟩, ⟨15, true, (3437/25000)⟩, ⟨568, true, (320731/1000000)⟩, ⟨456, true, (7317/25000)⟩, ⟨356, true, (6301/20000)⟩, ⟨259, true, (214249/500000)⟩, ⟨258, true, (90817/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨29, true, (23677/200000)⟩, ⟨56, true, (94581/500000)⟩, ⟨15, true, (3437/25000)⟩, ⟨568, true, (320731/1000000)⟩, ⟨456, true, (7317/25000)⟩, ⟨356, true, (6301/20000)⟩, ⟨259, true, (214249/500000)⟩, ⟨258, true, (90817/250000)⟩, ⟨245, true, (163531/500000)⟩, ⟨235, true, (168867/500000)⟩, ⟨14, true, (384303/1000000)⟩, ⟨38, true, (82491/250000)⟩, ⟨13, true, (310053/1000000)⟩, ⟨249, true, (70653/100000)⟩, ⟨124, true, (70653/100000)⟩, ⟨35, true, (141671/200000)⟩, ⟨367, true, (2581/20000)⟩, ⟨67, true, (21701/200000)⟩, ⟨37, true, (362037/1000000)⟩, ⟨247, true, (70531/500000)⟩, ⟨468, true, (35801/250000)⟩, ⟨17, true, (198303/1000000)⟩, ⟨16, true, (124053/1000000)⟩, ⟨378, true, (14609/100000)⟩, ⟨356, false, (550139/1000000)⟩, ⟨146, true, (389417/1000000)⟩, ⟨368, true, (35991/250000)⟩, ⟨289, true, (196597/500000)⟩, ⟨279, true, (157681/500000)⟩, ⟨28, true, (295349/1000000)⟩, ⟨89, true, (248887/1000000)⟩, ⟨149, true, (20609/200000)⟩, ⟨129, true, (3311/31250)⟩, ⟨248, true, (116777/1000000)⟩, ⟨148, true, (60297/200000)⟩, ⟨478, true, (23097/200000)⟩, ⟨158, false, (19075148733/25000000000)⟩, ⟨134, false, (433576590873/500000000000)⟩, ⟨128, false, (8333727293/10000000000)⟩, ⟨259, false, (183319/250000)⟩, ⟨249, false, (87097/100000)⟩, ⟨124, false, (87179696009/100000000000)⟩, ⟨58, false, (823406913711/1000000000000)⟩, ⟨14, false, (710603/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (138664284717/250000000000)⟩, ⟨35, false, (431153/500000)⟩, ⟨34, false, (405722914763/500000000000)⟩, ⟨28, false, (10615673139/20000000000)⟩, ⟨27, false, (21168603137/40000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (132846218919/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (111026794767/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (68847/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 28, 32, 36, 37, 39, 40, 42, 45, 48, 49, 52, 56, 66, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 1, [70, 33, 69, 14, 38], ⟨234, true, (5897/50000)⟩⟩, ⟨.polynomial 2, [9, 65, 14, 69, 40], ⟨246, true, (8193/62500)⟩⟩, ⟨.polynomial 70, [79, 62, 20, 11, 48], ⟨237, true, (75913/500000)⟩⟩, ⟨.polynomial 3, [18, 65, 14, 66, 50], ⟨358, true, (17147/125000)⟩⟩, ⟨.polynomial 4, [16, 0, 15, 65, 50], ⟨138, true, (261747/1000000)⟩⟩, ⟨.polynomial 6, [4, 39, 19, 67, 42], ⟨248, true, (58389/500000)⟩⟩, ⟨.polynomial 7, [21, 58, 7, 66, 30], ⟨57, true, (151723/1000000)⟩⟩, ⟨.polynomial 64, [75, 18, 10, 84, 14, 81, 53], ⟨268, true, (27339/250000)⟩⟩]
def state66 : List Endpoint := [⟨268, true, (27339/250000)⟩, ⟨57, true, (151723/1000000)⟩, ⟨248, true, (58389/500000)⟩, ⟨138, true, (261747/1000000)⟩, ⟨358, true, (17147/125000)⟩, ⟨237, true, (75913/500000)⟩, ⟨246, true, (8193/62500)⟩, ⟨234, true, (5897/50000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 17, [22, 79, 42, 83, 2, 30, 46], ⟨46, true, (8117/62500)⟩⟩, ⟨.polynomial 65, [43, 27, 4, 82, 71, 30, 46], ⟨78, true, (175209/1000000)⟩⟩, ⟨.polynomial 21, [75, 40, 38, 81, 74, 0, 58], ⟨679, true, (64781/500000)⟩⟩, ⟨.polynomial 78, [69, 75, 36, 17, 15, 43, 51], ⟨156, true, (241373/1000000)⟩⟩, ⟨.polynomial 76, [41, 43, 39, 22, 12, 46, 53], ⟨89, true, (31147/125000)⟩⟩, ⟨.polynomial 29, [74, 84, 15, 39, 25, 16, 59], ⟨168, true, (99073/500000)⟩⟩, ⟨.polynomial 72, [45, 6, 46, 34, 27, 0, 55], ⟨689, true, (190913/1000000)⟩⟩, ⟨.polynomial 30, [90, 6, 13], ⟨24, true, (8849/25000)⟩⟩]
def state67 : List Endpoint := [⟨24, true, (8849/25000)⟩, ⟨689, true, (190913/1000000)⟩, ⟨168, true, (99073/500000)⟩, ⟨89, true, (31147/125000)⟩, ⟨156, true, (241373/1000000)⟩, ⟨679, true, (64781/500000)⟩, ⟨78, true, (175209/1000000)⟩, ⟨46, true, (8117/62500)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 66, [91, 87, 8], ⟨28, true, (73839/250000)⟩⟩, ⟨.polynomial 34, [10, 7, 68], ⟨58, true, (104983/250000)⟩⟩, ⟨.polynomial 35, [15, 85, 78], ⟨235, true, (168913/500000)⟩⟩, ⟨.polynomial 39, [85, 11, 5], ⟨128, true, (200251/500000)⟩⟩, ⟨.polynomial 40, [85, 84, 9], ⟨279, true, (157781/500000)⟩⟩, ⟨.polynomial 74, [13, 85, 6], ⟨289, true, (393269/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [71, 87, 39, 97, 33, 91, 45], ⟨368, true, (143971/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [71, 15, 94, 98, 33, 37, 57], ⟨146, true, (97379/250000)⟩⟩]
def state68 : List Endpoint := [⟨146, true, (97379/250000)⟩, ⟨368, true, (143971/1000000)⟩, ⟨289, true, (393269/1000000)⟩, ⟨279, true, (157781/500000)⟩, ⟨128, true, (200251/500000)⟩, ⟨235, true, (168913/500000)⟩, ⟨58, true, (104983/250000)⟩, ⟨28, true, (73839/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [70, 84, 17, 42, 101, 5], ⟨237, true, (30373/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [70, 2, 96, 99, 40, 7], ⟨56, true, (189181/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [71, 3, 97, 100, 72, 22], ⟨356, false, (275069/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [71, 84, 20, 100, 98, 47, 30], ⟨678, true, (134733/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [71, 83, 49, 101, 11, 22, 8], ⟨278, true, (177281/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [72, 84, 50, 102, 40, 91, 24], ⟨378, true, (146097/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [71, 6, 96, 28, 43, 61], ⟨469, true, (331169/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [72, 7, 97, 29, 37, 87, 84], ⟨569, true, (242899/1000000)⟩⟩]
def state69 : List Endpoint := [⟨569, true, (242899/1000000)⟩, ⟨469, true, (331169/1000000)⟩, ⟨378, true, (146097/1000000)⟩, ⟨278, true, (177281/1000000)⟩, ⟨678, true, (134733/1000000)⟩, ⟨356, false, (275069/500000)⟩, ⟨56, true, (189181/1000000)⟩, ⟨237, true, (30373/200000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨569, true, (242899/1000000)⟩, ⟨469, true, (331169/1000000)⟩, ⟨378, true, (146097/1000000)⟩, ⟨278, true, (177281/1000000)⟩, ⟨678, true, (134733/1000000)⟩, ⟨356, false, (275069/500000)⟩, ⟨56, true, (189181/1000000)⟩, ⟨237, true, (30373/200000)⟩, ⟨146, true, (97379/250000)⟩, ⟨368, true, (143971/1000000)⟩, ⟨289, true, (393269/1000000)⟩, ⟨279, true, (157781/500000)⟩, ⟨28, true, (73839/250000)⟩, ⟨24, true, (8849/25000)⟩, ⟨89, true, (31147/125000)⟩, ⟨156, true, (241373/1000000)⟩, ⟨78, true, (175209/1000000)⟩, ⟨246, true, (8193/62500)⟩, ⟨456, true, (7317/25000)⟩, ⟨356, true, (6301/20000)⟩, ⟨14, true, (384303/1000000)⟩, ⟨38, true, (82491/250000)⟩, ⟨13, true, (310053/1000000)⟩, ⟨249, true, (70653/100000)⟩, ⟨124, true, (70653/100000)⟩, ⟨35, true, (141671/200000)⟩, ⟨367, true, (2581/20000)⟩, ⟨247, true, (70531/500000)⟩, ⟨149, true, (20609/200000)⟩, ⟨129, true, (3311/31250)⟩, ⟨148, true, (60297/200000)⟩, ⟨478, true, (23097/200000)⟩, ⟨158, false, (19075148733/25000000000)⟩, ⟨134, false, (433576590873/500000000000)⟩, ⟨249, false, (87097/100000)⟩, ⟨124, false, (87179696009/100000000000)⟩, ⟨58, false, (823406913711/1000000000000)⟩, ⟨14, false, (710603/1000000)⟩, ⟨38, false, (138664284717/250000000000)⟩, ⟨35, false, (431153/500000)⟩, ⟨34, false, (405722914763/500000000000)⟩, ⟨28, false, (10615673139/20000000000)⟩, ⟨27, false, (21168603137/40000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (132846218919/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (111026794767/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (68847/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 19, 20, 22, 30, 36, 37, 42, 43, 44, 45, 46, 47, 48, 51, 63, 64, 66, 67, 68, 69, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [34, 1, 57, 17, 68, 20, 64], ⟨16, true, (15513/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [35, 48, 12, 28, 69, 21, 65], ⟨17, true, (99271/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [7, 47, 28, 55, 27, 8], ⟨57, true, (151727/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [8, 48, 29, 56, 57, 18], ⟨157, true, (16831/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [36, 47, 48, 0, 29, 26, 25], ⟨37, true, (181057/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [37, 48, 49, 1, 11, 4, 68], ⟨67, true, (54257/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [38, 49, 50, 2, 25, 58, 15], ⟨367, true, (129059/1000000)⟩⟩, ⟨.polynomial 45, [1, 52], ⟨35, true, (177091/250000)⟩⟩]
def state70 : List Endpoint := [⟨35, true, (177091/250000)⟩, ⟨367, true, (129059/1000000)⟩, ⟨67, true, (54257/500000)⟩, ⟨37, true, (181057/500000)⟩, ⟨157, true, (16831/125000)⟩, ⟨57, true, (151727/1000000)⟩, ⟨17, true, (99271/500000)⟩, ⟨16, true, (15513/125000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 50, [74, 7, 60], ⟨13, true, (38763/125000)⟩⟩, ⟨.polynomial 51, [75, 72, 18], ⟨38, true, (329971/1000000)⟩⟩, ⟨.polynomial 52, [75, 8, 58], ⟨14, true, (192271/500000)⟩⟩, ⟨.polynomial 68, [8, 27, 55], ⟨58, true, (13123/31250)⟩⟩, ⟨.polynomial 53, [19, 72, 65], ⟨235, true, (67573/200000)⟩⟩, ⟨.polynomial 55, [73, 16, 57], ⟨258, true, (363281/1000000)⟩⟩, ⟨.polynomial 56, [75, 71, 14], ⟨259, true, (428899/1000000)⟩⟩, ⟨.polynomial 59, [68, 8, 60], ⟨356, true, (315059/1000000)⟩⟩]
def state71 : List Endpoint := [⟨356, true, (315059/1000000)⟩, ⟨259, true, (428899/1000000)⟩, ⟨258, true, (363281/1000000)⟩, ⟨235, true, (67573/200000)⟩, ⟨58, true, (13123/31250)⟩, ⟨14, true, (192271/500000)⟩, ⟨38, true, (329971/1000000)⟩, ⟨13, true, (38763/125000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 62, [61, 60, 20], ⟨568, true, (320733/1000000)⟩⟩, ⟨.polynomial 0, [9, 80, 83, 5, 55], ⟨56, true, (189183/1000000)⟩⟩, ⟨.polynomial 75, [31, 47, 86, 41, 53], ⟨29, true, (118387/1000000)⟩⟩, ⟨.polynomial 70, [88, 72, 14, 6, 58], ⟨237, true, (18989/125000)⟩⟩, ⟨.polynomial 3, [12, 75, 10, 76, 60], ⟨358, true, (68589/500000)⟩⟩, ⟨.polynomial 4, [12, 0, 11, 75, 60], ⟨138, true, (818/3125)⟩⟩, ⟨.polynomial 7, [14, 67, 4, 75, 27], ⟨57, true, (9483/62500)⟩⟩, ⟨.polynomial 64, [84, 13, 6, 92, 9, 89, 62], ⟨268, true, (54679/500000)⟩⟩]
def state72 : List Endpoint := [⟨268, true, (54679/500000)⟩, ⟨57, true, (9483/62500)⟩, ⟨138, true, (818/3125)⟩, ⟨358, true, (68589/500000)⟩, ⟨237, true, (18989/125000)⟩, ⟨29, true, (118387/1000000)⟩, ⟨56, true, (189183/1000000)⟩, ⟨568, true, (320733/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 65, [54, 19, 2, 89, 79, 22, 57], ⟨78, true, (175263/1000000)⟩⟩, ⟨.polynomial 21, [83, 39, 36, 88, 82, 0, 66], ⟨679, true, (129657/1000000)⟩⟩, ⟨.polynomial 78, [77, 83, 34, 11, 44, 55, 60], ⟨156, true, (241601/1000000)⟩⟩, ⟨.polynomial 76, [39, 55, 37, 16, 8, 57, 62], ⟨89, true, (124659/500000)⟩⟩, ⟨.polynomial 26, [20, 59, 7, 93, 18, 78, 64], ⟨347, true, (9507/62500)⟩⟩, ⟨.polynomial 34, [6, 4, 73], ⟨58, true, (419991/1000000)⟩⟩, ⟨.polynomial 35, [10, 90, 83], ⟨235, true, (42239/125000)⟩⟩, ⟨.polynomial 40, [89, 88, 5], ⟨279, true, (315657/1000000)⟩⟩]
def state73 : List Endpoint := [⟨279, true, (315657/1000000)⟩, ⟨235, true, (42239/125000)⟩, ⟨58, true, (419991/1000000)⟩, ⟨347, true, (9507/62500)⟩, ⟨89, true, (124659/500000)⟩, ⟨156, true, (241601/1000000)⟩, ⟨679, true, (129657/1000000)⟩, ⟨78, true, (175263/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨279, true, (315657/1000000)⟩, ⟨235, true, (42239/125000)⟩, ⟨58, true, (419991/1000000)⟩, ⟨347, true, (9507/62500)⟩, ⟨89, true, (124659/500000)⟩, ⟨156, true, (241601/1000000)⟩, ⟨268, true, (54679/500000)⟩, ⟨57, true, (9483/62500)⟩, ⟨356, true, (315059/1000000)⟩, ⟨259, true, (428899/1000000)⟩, ⟨14, true, (192271/500000)⟩, ⟨38, true, (329971/1000000)⟩, ⟨13, true, (38763/125000)⟩, ⟨35, true, (177091/250000)⟩, ⟨367, true, (129059/1000000)⟩, ⟨67, true, (54257/500000)⟩, ⟨37, true, (181057/500000)⟩, ⟨378, true, (146097/1000000)⟩, ⟨356, false, (275069/500000)⟩, ⟨246, true, (8193/62500)⟩, ⟨249, true, (70653/100000)⟩, ⟨124, true, (70653/100000)⟩, ⟨247, true, (70531/500000)⟩, ⟨149, true, (20609/200000)⟩, ⟨148, true, (60297/200000)⟩, ⟨478, true, (23097/200000)⟩, ⟨158, false, (19075148733/25000000000)⟩, ⟨134, false, (433576590873/500000000000)⟩, ⟨249, false, (87097/100000)⟩, ⟨124, false, (87179696009/100000000000)⟩, ⟨14, false, (710603/1000000)⟩, ⟨38, false, (138664284717/250000000000)⟩, ⟨35, false, (431153/500000)⟩, ⟨34, false, (405722914763/500000000000)⟩, ⟨28, false, (10615673139/20000000000)⟩, ⟨27, false, (21168603137/40000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (132846218919/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (111026794767/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (68847/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 8, 9, 16, 17, 21, 22, 23, 24, 25, 26, 27, 34, 37, 49, 55, 56, 59, 60, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [35, 51, 15, 60, 11, 55, 17], ⟨368, true, (71987/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [35, 7, 57, 61, 11, 22, 25], ⟨146, true, (194783/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, false⟩, [34, 48, 9, 18, 64, 3], ⟨237, true, (151931/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [34, 2, 59, 62, 16, 5], ⟨56, true, (23649/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [35, 3, 60, 63, 62, 7, 29], ⟨467, true, (106681/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [34, 3, 57, 24, 25, 28], ⟨469, true, (33121/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [35, 4, 58, 25, 15, 48, 45], ⟨569, true, (243097/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [35, 1, 57, 26, 68, 17, 64], ⟨16, true, (12413/100000)⟩⟩]
def state74 : List Endpoint := [⟨16, true, (12413/100000)⟩, ⟨569, true, (243097/1000000)⟩, ⟨469, true, (33121/100000)⟩, ⟨467, true, (106681/1000000)⟩, ⟨56, true, (23649/125000)⟩, ⟨237, true, (151931/1000000)⟩, ⟨146, true, (194783/500000)⟩, ⟨368, true, (71987/500000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [36, 48, 8, 30, 69, 18, 65], ⟨17, true, (9933/50000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [27, 47, 23, 55, 56, 14], ⟨157, true, (67343/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [36, 46, 47, 0, 23, 22, 21], ⟨37, true, (362153/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [37, 47, 48, 1, 7, 3, 67], ⟨67, true, (54259/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [38, 48, 49, 2, 20, 57, 11], ⟨367, true, (129063/1000000)⟩⟩, ⟨.polynomial 45, [1, 51], ⟨35, true, (44273/62500)⟩⟩, ⟨.polynomial 46, [65, 9], ⟨124, true, (706531/1000000)⟩⟩, ⟨.polynomial 47, [66, 10], ⟨249, true, (706531/1000000)⟩⟩]
def state75 : List Endpoint := [⟨249, true, (706531/1000000)⟩, ⟨124, true, (706531/1000000)⟩, ⟨35, true, (44273/62500)⟩, ⟨367, true, (129063/1000000)⟩, ⟨67, true, (54259/500000)⟩, ⟨37, true, (362153/1000000)⟩, ⟨157, true, (67343/500000)⟩, ⟨17, true, (9933/50000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨249, true, (706531/1000000)⟩, ⟨124, true, (706531/1000000)⟩, ⟨35, true, (44273/62500)⟩, ⟨367, true, (129063/1000000)⟩, ⟨37, true, (362153/1000000)⟩, ⟨17, true, (9933/50000)⟩, ⟨16, true, (12413/100000)⟩, ⟨569, true, (243097/1000000)⟩, ⟨467, true, (106681/1000000)⟩, ⟨237, true, (151931/1000000)⟩, ⟨146, true, (194783/500000)⟩, ⟨368, true, (71987/500000)⟩, ⟨279, true, (315657/1000000)⟩, ⟨89, true, (124659/500000)⟩, ⟨356, false, (275069/500000)⟩, ⟨149, true, (20609/200000)⟩, ⟨148, true, (60297/200000)⟩, ⟨158, false, (19075148733/25000000000)⟩, ⟨134, false, (433576590873/500000000000)⟩, ⟨249, false, (87097/100000)⟩, ⟨14, false, (710603/1000000)⟩, ⟨35, false, (431153/500000)⟩, ⟨34, false, (405722914763/500000000000)⟩, ⟨28, false, (10615673139/20000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (132846218919/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (111026794767/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (68847/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 5, 7, 8, 9, 11, 13, 14, 15, 16, 20, 34, 39, 40, 42, 43, 44, 46, 48, 49, 50, 52, 53, 54, 55, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 72, 73, 74, 75, 77, 78] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 50, [43, 6, 31], ⟨13, true, (31013/100000)⟩⟩, ⟨.polynomial 51, [44, 41, 12], ⟨38, true, (164987/500000)⟩⟩, ⟨.polynomial 52, [44, 7, 30], ⟨14, true, (19233/50000)⟩⟩, ⟨.polynomial 53, [12, 41, 35], ⟨235, true, (337931/1000000)⟩⟩, ⟨.polynomial 56, [43, 40, 11], ⟨259, true, (429097/1000000)⟩⟩, ⟨.polynomial 59, [37, 8, 31], ⟨356, true, (315063/1000000)⟩⟩, ⟨.polynomial 77, [35, 14, 32], ⟨456, true, (292681/1000000)⟩⟩, ⟨.polynomial 70, [52, 39, 11, 3, 28], ⟨237, true, (30391/200000)⟩⟩]
def state76 : List Endpoint := [⟨237, true, (30391/200000)⟩, ⟨456, true, (292681/1000000)⟩, ⟨356, true, (315063/1000000)⟩, ⟨259, true, (429097/1000000)⟩, ⟨235, true, (337931/1000000)⟩, ⟨14, true, (19233/50000)⟩, ⟨38, true, (164987/500000)⟩, ⟨13, true, (31013/100000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 3, [10, 42, 6, 43, 30], ⟨358, true, (137179/1000000)⟩⟩, ⟨.polynomial 4, [8, 0, 7, 42, 30], ⟨138, true, (130883/500000)⟩⟩, ⟨.polynomial 9, [54, 25, 51, 11, 30], ⟨129, true, (105953/1000000)⟩⟩, ⟨.polynomial 65, [27, 15, 1, 53, 45, 16, 29], ⟨78, true, (17529/100000)⟩⟩, ⟨.polynomial 21, [49, 25, 24, 52, 48, 0, 35], ⟨679, true, (129703/1000000)⟩⟩, ⟨.polynomial 78, [43, 49, 23, 8, 6, 2, 32], ⟨156, true, (48343/200000)⟩⟩, ⟨.polynomial 35, [6, 52, 46], ⟨235, true, (67591/200000)⟩⟩, ⟨.polynomial 40, [52, 51, 2], ⟨279, true, (315703/1000000)⟩⟩]
def state77 : List Endpoint := [⟨279, true, (315703/1000000)⟩, ⟨235, true, (67591/200000)⟩, ⟨156, true, (48343/200000)⟩, ⟨679, true, (129703/1000000)⟩, ⟨78, true, (17529/100000)⟩, ⟨129, true, (105953/1000000)⟩, ⟨138, true, (130883/500000)⟩, ⟨358, true, (137179/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨279, true, (315703/1000000)⟩, ⟨235, true, (67591/200000)⟩, ⟨156, true, (48343/200000)⟩, ⟨356, true, (315063/1000000)⟩, ⟨259, true, (429097/1000000)⟩, ⟨14, true, (19233/50000)⟩, ⟨38, true, (164987/500000)⟩, ⟨13, true, (31013/100000)⟩, ⟨249, true, (706531/1000000)⟩, ⟨35, true, (44273/62500)⟩, ⟨367, true, (129063/1000000)⟩, ⟨356, false, (275069/500000)⟩, ⟨148, true, (60297/200000)⟩, ⟨158, false, (19075148733/25000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (111026794767/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 10, 11, 13, 14, 15, 16, 18, 19, 30, 32, 33, 40, 41, 42, 43, 44, 48, 49, 50, 52, 56, 57, 59, 60] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [11, 16, 10, 19, 20, 2], ⟨157, true, (67353/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [14, 15, 16, 0, 10, 8, 7], ⟨37, true, (362173/1000000)⟩⟩]
def state78 : List Endpoint := [⟨37, true, (362173/1000000)⟩, ⟨157, true, (67353/500000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-164987/500000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-44273/62500),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-19233/50000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2]), (-1,[1]), ((-67591/200000),[])]
def factor6 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-706531/1000000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-429097/1000000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-60297/200000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-362173/1000000),[])]
def factor17 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-315703/1000000),[])]
def factor18 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-315063/1000000),[])]
def factor19 : Polynomial := [(1,[2]),(-1,[4])]
def factor20 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[7]), (1,[0])]
def factor25 : Polynomial := [(1,[4]),(-1,[3])]
def factor26 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation27
def factor27 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state78, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (164987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((164987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (44273/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((44273/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (19233/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((19233/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (67591/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((67591/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (706531/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((706531/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (429097/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((429097/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨148, true, (60297/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((60297/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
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
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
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
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (362173/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((362173/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (315703/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((315703/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (315063/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((315063/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.depth_factors.1
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 2).2.1) (p.square 2).2.2.1
    change 0 ≤ (1-(X 2).1)*(X 2).2 at hExtra
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]
  · have he := p.projected_budgets.2.t7
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order.2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation27.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation27.rel.index facts true).getD [] = (CoordinateRelation27.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.rel.terms) hs (by decide +kernel) hr
    unfold factor27
    norm_num [CoordinateRelation27.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((85167/500000),(243629/500000)), ((132363/1000000),(519917/1000000)), ((28301/50000),(856913/1000000)), ((343/800),(856913/1000000)), ((56141/100000),(856913/1000000)), ((276851/500000),(435827/500000)), ((225313/1000000),(271133/500000)), ((85167/500000),(433521/1000000)), ((28001/62500),(382327/500000)), ((27553/62500),(772581/1000000)), ((779609/1000000),1), ((103959/500000),(559483/1000000)), ((132363/1000000),(17151/40000)), ((389533/500000),1)]

def box0 : Box := [((813/5000),(488543/1000000)), ((65437/500000),(524351/1000000)), ((558719/1000000),(431153/500000)), ((42711/100000),(431153/500000)), ((555127/1000000),(431153/500000)), ((27363/50000),(873203/1000000)), ((44371/200000),(275213/500000)), ((813/5000),(43949/100000)), ((439599/1000000),(77001/100000)), ((27051/62500),(193987/250000)), ((47481/62500),1), ((199407/1000000),(564513/1000000)), ((65437/500000),(436941/1000000)), ((193017/250000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(65437/500000)⟩, ⟨1,11,true,(199407/1000000)⟩, ⟨2,2,true,(558719/1000000)⟩, ⟨3,0,false,(488543/1000000)⟩, ⟨3,5,true,(27363/50000)⟩, ⟨4,12,true,(65437/500000)⟩, ⟨5,1,false,(524351/1000000)⟩, ⟨6,13,true,(193017/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((813/5000),(488543/1000000)), ((65437/500000),(524351/1000000)), ((558719/1000000),(214927/250000)), ((42711/100000),(431153/500000)), ((559971/1000000),(431153/500000)), ((27363/50000),(872853/1000000)), ((44371/200000),(275213/500000)), ((10417/62500),(43949/100000)), ((439599/1000000),(77001/100000)), ((27051/62500),(775217/1000000)), ((384307/500000),1), ((199407/1000000),(563343/1000000)), ((65437/500000),(433209/1000000)), ((193017/250000),1)]
def cutGroup1 : List Cut := [⟨7,4,true,(559971/1000000)⟩, ⟨7,12,false,(433209/1000000)⟩, ⟨8,2,false,(214927/250000)⟩, ⟨8,10,true,(384307/500000)⟩, ⟨9,11,false,(563343/1000000)⟩, ⟨10,5,false,(872853/1000000)⟩, ⟨11,9,false,(775217/1000000)⟩, ⟨12,7,true,(10417/62500)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((813/5000),(488543/1000000)), ((65437/500000),(524351/1000000)), ((559971/1000000),(214927/250000)), ((42711/100000),(431153/500000)), ((559971/1000000),(214927/250000)), ((27363/50000),(872853/1000000)), ((111937/500000),(27289/50000)), ((10417/62500),(87343/200000)), ((446577/1000000),(768723/1000000)), ((219241/500000),(775217/1000000)), ((384307/500000),1), ((199407/1000000),(563343/1000000)), ((65437/500000),(433209/1000000)), ((193017/250000),1)]
def cutGroup2 : List Cut := [⟨13,7,false,(87343/200000)⟩, ⟨14,6,true,(111937/500000)⟩, ⟨15,8,false,(768723/1000000)⟩, ⟨16,9,true,(219241/500000)⟩, ⟨17,8,true,(446577/1000000)⟩, ⟨18,6,false,(27289/50000)⟩, ⟨19,2,true,(559971/1000000)⟩, ⟨19,4,false,(214927/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((10417/62500),(488543/1000000)), ((131023/1000000),(524351/1000000)), ((559971/1000000),(214927/250000)), ((428089/1000000),(214927/250000)), ((559971/1000000),(214927/250000)), ((547671/1000000),(872399/1000000)), ((111937/500000),(27289/50000)), ((10417/62500),(87343/200000)), ((446577/1000000),(768723/1000000)), ((219241/500000),(775217/1000000)), ((384307/500000),1), ((199407/1000000),(563343/1000000)), ((131023/1000000),(433209/1000000)), ((193017/250000),1)]
def cutGroup3 : List Cut := [⟨20,3,true,(26751/62500)⟩, ⟨21,5,false,(872399/1000000)⟩, ⟨22,12,true,(131023/1000000)⟩, ⟨23,1,true,(131023/1000000)⟩, ⟨24,0,true,(10417/62500)⟩, ⟨25,3,false,(214927/250000)⟩, ⟨26,3,true,(428089/1000000)⟩, ⟨27,5,true,(547671/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((10417/62500),(487739/1000000)), ((131779/1000000),(521753/1000000)), ((17619/31250),(214927/250000)), ((428089/1000000),(214927/250000)), ((559971/1000000),(214927/250000)), ((137833/250000),(872399/1000000)), ((111937/500000),(27289/50000)), ((10417/62500),(87343/200000)), ((446577/1000000),(768723/1000000)), ((219241/500000),(775217/1000000)), ((384307/500000),1), ((205369/1000000),(563343/1000000)), ((131779/1000000),(433209/1000000)), ((194077/250000),1)]
def cutGroup4 : List Cut := [⟨0,1,true,(131779/1000000)⟩, ⟨1,11,true,(205369/1000000)⟩, ⟨2,2,true,(17619/31250)⟩, ⟨3,0,false,(487739/1000000)⟩, ⟨3,5,true,(137833/250000)⟩, ⟨4,12,true,(131779/1000000)⟩, ⟨5,1,false,(521753/1000000)⟩, ⟨6,13,true,(194077/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((10417/62500),(487739/1000000)), ((131779/1000000),(521753/1000000)), ((17619/31250),(53617/62500)), ((428089/1000000),(214927/250000)), ((140219/250000),(214927/250000)), ((137833/250000),(872241/1000000)), ((111937/500000),(27289/50000)), ((84521/500000),(87343/200000)), ((446577/1000000),(768723/1000000)), ((219241/500000),(154729/200000)), ((388091/500000),1), ((205369/1000000),(70133/125000)), ((131779/1000000),(430611/1000000)), ((194077/250000),1)]
def cutGroup5 : List Cut := [⟨7,4,true,(140219/250000)⟩, ⟨7,12,false,(430611/1000000)⟩, ⟨8,2,false,(53617/62500)⟩, ⟨8,10,true,(388091/500000)⟩, ⟨9,11,false,(70133/125000)⟩, ⟨10,5,false,(872241/1000000)⟩, ⟨11,9,false,(154729/200000)⟩, ⟨12,7,true,(84521/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((10417/62500),(487739/1000000)), ((131779/1000000),(521753/1000000)), ((17619/31250),(53617/62500)), ((214231/500000),(214927/250000)), ((140219/250000),(53617/62500)), ((137833/250000),(872241/1000000)), ((224779/1000000),(67951/125000)), ((84521/500000),(434759/1000000)), ((223741/500000),(766293/1000000)), ((13749/31250),(154729/200000)), ((388091/500000),1), ((205369/1000000),(70133/125000)), ((131779/1000000),(430611/1000000)), ((194077/250000),1)]
def cutGroup6 : List Cut := [⟨13,7,false,(434759/1000000)⟩, ⟨14,6,true,(224779/1000000)⟩, ⟨15,8,false,(766293/1000000)⟩, ⟨16,9,true,(13749/31250)⟩, ⟨17,8,true,(223741/500000)⟩, ⟨18,6,false,(67951/125000)⟩, ⟨19,4,false,(53617/62500)⟩, ⟨20,3,true,(214231/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((84521/500000),(487739/1000000)), ((132313/1000000),(521753/1000000)), ((17619/31250),(53617/62500)), ((214253/500000),(53617/62500)), ((140219/250000),(53617/62500)), ((137833/250000),(435959/500000)), ((224779/1000000),(67951/125000)), ((84521/500000),(434759/1000000)), ((223741/500000),(766293/1000000)), ((13749/31250),(154729/200000)), ((388091/500000),1), ((103959/500000),(70133/125000)), ((32967/250000),(430611/1000000)), ((194077/250000),1)]
def cutGroup7 : List Cut := [⟨21,5,false,(435959/500000)⟩, ⟨22,12,true,(32967/250000)⟩, ⟨23,1,true,(32967/250000)⟩, ⟨24,0,true,(84521/500000)⟩, ⟨25,3,false,(53617/62500)⟩, ⟨26,3,true,(214253/500000)⟩, ⟨0,1,true,(132313/1000000)⟩, ⟨1,11,true,(103959/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((84521/500000),(243629/500000)), ((132313/1000000),(519917/1000000)), ((28301/50000),(53617/62500)), ((214253/500000),(53617/62500)), ((56141/100000),(53617/62500)), ((276851/500000),(435959/500000)), ((224779/1000000),(67951/125000)), ((84521/500000),(434759/1000000)), ((223741/500000),(766293/1000000)), ((13749/31250),(154729/200000)), ((388091/500000),1), ((103959/500000),(70133/125000)), ((132313/1000000),(17151/40000)), ((389533/500000),1)]
def cutGroup8 : List Cut := [⟨2,2,true,(28301/50000)⟩, ⟨3,0,false,(243629/500000)⟩, ⟨3,5,true,(276851/500000)⟩, ⟨4,12,true,(132313/1000000)⟩, ⟨5,1,false,(519917/1000000)⟩, ⟨6,13,true,(389533/500000)⟩, ⟨7,4,true,(56141/100000)⟩, ⟨7,12,false,(17151/40000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((84521/500000),(243629/500000)), ((132313/1000000),(519917/1000000)), ((28301/50000),(856913/1000000)), ((214253/500000),(53617/62500)), ((56141/100000),(53617/62500)), ((276851/500000),(871823/1000000)), ((225313/1000000),(67951/125000)), ((85167/500000),(433521/1000000)), ((223741/500000),(766293/1000000)), ((13749/31250),(772581/1000000)), ((779609/1000000),1), ((103959/500000),(559483/1000000)), ((132313/1000000),(17151/40000)), ((389533/500000),1)]
def cutGroup9 : List Cut := [⟨8,2,false,(856913/1000000)⟩, ⟨8,10,true,(779609/1000000)⟩, ⟨9,11,false,(559483/1000000)⟩, ⟨10,5,false,(871823/1000000)⟩, ⟨11,9,false,(772581/1000000)⟩, ⟨12,7,true,(85167/500000)⟩, ⟨13,7,false,(433521/1000000)⟩, ⟨14,6,true,(225313/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((84521/500000),(243629/500000)), ((132313/1000000),(519917/1000000)), ((28301/50000),(856913/1000000)), ((214363/500000),(53617/62500)), ((56141/100000),(856913/1000000)), ((276851/500000),(435827/500000)), ((225313/1000000),(271133/500000)), ((85167/500000),(433521/1000000)), ((28001/62500),(382327/500000)), ((27553/62500),(772581/1000000)), ((779609/1000000),1), ((103959/500000),(559483/1000000)), ((132363/1000000),(17151/40000)), ((389533/500000),1)]
def cutGroup10 : List Cut := [⟨15,8,false,(382327/500000)⟩, ⟨16,9,true,(27553/62500)⟩, ⟨17,8,true,(28001/62500)⟩, ⟨18,6,false,(271133/500000)⟩, ⟨19,4,false,(856913/1000000)⟩, ⟨20,3,true,(214363/500000)⟩, ⟨21,5,false,(435827/500000)⟩, ⟨22,12,true,(132363/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨23,1,true,(132363/1000000)⟩, ⟨24,0,true,(85167/500000)⟩, ⟨25,3,false,(856913/1000000)⟩, ⟨26,3,true,(343/800)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state78, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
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
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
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
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  exact coordinate_bounds p hbox hs hstate78


end Stage1

theorem bounds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpppmp.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hHQR
  exact Stage1.phaseOne_box p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.BoundsRpppmpppm
