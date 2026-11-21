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

/-! The scalar contradiction of the AB/EF route Rpppmpmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rpppmpmpm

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

def facts : List SFact := [Bracket.fact (2,5,6) true, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,8) true, Bracket.fact (7,2,5) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,8) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb16 := (Bracket.fact (7,9,2) true) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,8) true) :: (Bracket.fact (1,6,8) true) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .hull 5, .central true, .hull 4, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .hull 6, .central true, .hull 4, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩]) ht8 (by rfl)
  let tb19 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,3) true) :: tb16
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht16 (by rfl)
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

def seeds : List Endpoint := [⟨158, false, (196235072879/250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5463177659/11000000000)⟩, ⟨349, false, (20550515423/25000000000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨345, false, (25532069711/50000000000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨125, false, (413764206491/500000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨13, false, (81297539141/125000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25743655491/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109840076979/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (101370544741/200000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,5,8) false (5463177659/11000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((5463177659/11000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (20550515423/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((20550515423/25000000000))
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
    cap_seed hs (3,4,5) true (25532069711/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((25532069711/50000000000))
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
    cap_seed hs (2,5,1) true (413764206491/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((413764206491/500000000000))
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
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (25743655491/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-25743655491/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (101370544741/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-101370544741/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(-1,[245, 269]), (1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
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
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(-1,[35, 578]), (1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(-1,[135, 578]), (-1,[357, 158]), (1,[358, 157])]]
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
def rel : Relation := Relation.six 0 4 3 5 7 8
def clause : Clause := [[(-1,[357, 48]), (-1,[578, 34]), (1,[378, 45]), (-1,[358, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 6 3 5 1 8
def clause : Clause := [[(-1,[135, 68]), (-1,[158, 36]), (1,[138, 56]), (-1,[358, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 8 2 4 1 9
def clause : Clause := [[(1,[124, 89]), (-1,[149, 28]), (-1,[129, 48]), (-1,[249, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(-1,[256, 89]), (1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (1,[17, 345]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 5 0 4 7 8
def clause : Clause := [[(-1,[47, 358]), (-1,[478, 35]), (1,[78, 345]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(-1,[146, 357]), (1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 6 2 4 1 8
def clause : Clause := [[(-1,[124, 368]), (-1,[148, 236]), (1,[128, 346]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 5 7 2 3 4 9
def clause : Clause := [[(-1,[234, 579]), (1,[349, 257]), (-1,[249, 357]), (-1,[239, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [[(-1,[357]), (-1,[378]), (1,[358]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 0 8 2 3 5 6
def clause : Clause := [[(-1,[235, 68]), (1,[356, 28]), (-1,[256, 38]), (-1,[236, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 2 6 3 5 1 8
def clause : Clause := [[(1,[135, 268]), (-1,[158, 236]), (-1,[138, 256]), (-1,[358, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 4 7 0 3 1 8
def clause : Clause := [[(-1,[13, 478]), (-1,[138, 47]), (1,[18, 347]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.supportPent (5,6,2,3,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨1,3,5,8,9⟩
def clause : Clause := [[(1,[135, 189]), (-1,[138, 159]), (-1,[139, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 1 6 2 4 5 9
def clause : Clause := [[(-1,[245, 169]), (-1,[459, 126]), (-1,[259, 146]), (1,[249, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C41.terms (by
      have h := p.upper_area.2
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 9) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,6,2,3,8) true (by decide +kernel) (by decide +kernel),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [57, 51, 55, 52, 6], ⟨234, true, (108011/1000000)⟩⟩, ⟨.polynomial 1, [54, 44, 51, 50, 8], ⟨246, true, (4869/40000)⟩⟩, ⟨.polynomial 2, [69, 39, 67, 42, 18], ⟨356, true, (89/625)⟩⟩, ⟨.polynomial 3, [69, 41, 67, 43, 20], ⟨138, true, (15439/62500)⟩⟩, ⟨.polynomial 4, [61, 42, 59, 44, 5], ⟨235, true, (178721/1000000)⟩⟩, ⟨.polynomial 5, [76, 37, 67, 57, 18], ⟨247, true, (24137/200000)⟩⟩, ⟨.polynomial 6, [5, 37, 58, 47, 10], ⟨248, true, (27177/250000)⟩⟩, ⟨.polynomial 7, [74, 31, 68, 46, 9], ⟨57, true, (147153/1000000)⟩⟩]
def state0 : List Endpoint := [⟨57, true, (147153/1000000)⟩, ⟨248, true, (27177/250000)⟩, ⟨247, true, (24137/200000)⟩, ⟨235, true, (178721/1000000)⟩, ⟨138, true, (15439/62500)⟩, ⟨356, true, (89/625)⟩, ⟨246, true, (4869/40000)⟩, ⟨234, true, (108011/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [48, 32, 47, 34, 10], ⟨157, true, (14381/100000)⟩⟩, ⟨.polynomial 9, [79, 39, 68, 61, 22], ⟨129, true, (48807/500000)⟩⟩, ⟨.polynomial 10, [76, 41, 73, 6, 14], ⟨18, true, (168511/1000000)⟩⟩, ⟨.polynomial 11, [77, 36, 70, 51, 23], ⟨139, true, (54909/500000)⟩⟩, ⟨.polynomial 12, [76, 43, 1, 53, 13], ⟨48, true, (5421/40000)⟩⟩, ⟨.polynomial 13, [63, 38, 3, 47, 20], ⟨149, true, (99033/1000000)⟩⟩, ⟨.polynomial 14, [66, 78, 45, 86, 7, 80, 20], ⟨34, true, (298293/1000000)⟩⟩, ⟨.polynomial 15, [54, 2, 39, 0, 53, 77, 29], ⟨378, true, (3843/40000)⟩⟩]
def state1 : List Endpoint := [⟨378, true, (3843/40000)⟩, ⟨34, true, (298293/1000000)⟩, ⟨149, true, (99033/1000000)⟩, ⟨48, true, (5421/40000)⟩, ⟨139, true, (54909/500000)⟩, ⟨18, true, (168511/1000000)⟩, ⟨129, true, (48807/500000)⟩, ⟨157, true, (14381/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [68, 74, 47, 85, 9, 76, 22], ⟨46, true, (60039/500000)⟩⟩, ⟨.polynomial 17, [57, 75, 43, 82, 55, 77, 18], ⟨56, true, (141117/1000000)⟩⟩, ⟨.polynomial 18, [4, 86, 8, 5, 68, 7, 28], ⟨89, true, (90281/500000)⟩⟩, ⟨.polynomial 19, [68, 0, 62, 80, 66, 77, 38], ⟨569, true, (126593/1000000)⟩⟩, ⟨.polynomial 20, [57, 70, 42, 19, 8, 18, 30], ⟨369, true, (50319/500000)⟩⟩, ⟨.polynomial 21, [86, 69, 79, 16, 85, 70, 41], ⟨368, true, (99297/1000000)⟩⟩, ⟨.polynomial 22, [85, 61, 54, 89, 84, 62, 27], ⟨17, true, (232181/1000000)⟩⟩, ⟨.polynomial 23, [85, 61, 51, 90, 10, 62, 28], ⟨78, true, (41951/250000)⟩⟩]
def state2 : List Endpoint := [⟨78, true, (41951/250000)⟩, ⟨17, true, (232181/1000000)⟩, ⟨368, true, (99297/1000000)⟩, ⟨369, true, (50319/500000)⟩, ⟨569, true, (126593/1000000)⟩, ⟨89, true, (90281/500000)⟩, ⟨56, true, (141117/1000000)⟩, ⟨46, true, (60039/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [57, 63, 53, 64, 56, 21, 29], ⟨167, true, (33161/200000)⟩⟩, ⟨.polynomial 25, [77, 3, 56, 81, 18, 62, 31], ⟨346, true, (25059/200000)⟩⟩, ⟨.polynomial 26, [93, 54, 64, 88, 90, 61, 37], ⟨347, true, (115811/1000000)⟩⟩, ⟨.polynomial 27, [26, 50, 77, 66, 81, 62, 30], ⟨257, true, (122301/1000000)⟩⟩, ⟨.polynomial 28, [97, 11, 26], ⟨24, true, (334803/1000000)⟩⟩, ⟨.polynomial 29, [94, 12, 3], ⟨34, true, (338373/1000000)⟩⟩, ⟨.polynomial 30, [95, 88, 8], ⟨38, true, (285297/1000000)⟩⟩, ⟨.polynomial 31, [93, 8, 63], ⟨14, true, (418181/1000000)⟩⟩]
def state3 : List Endpoint := [⟨14, true, (418181/1000000)⟩, ⟨38, true, (285297/1000000)⟩, ⟨34, true, (338373/1000000)⟩, ⟨24, true, (334803/1000000)⟩, ⟨257, true, (122301/1000000)⟩, ⟨347, true, (115811/1000000)⟩, ⟨346, true, (25059/200000)⟩, ⟨167, true, (33161/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [24, 8, 56], ⟨58, true, (407957/1000000)⟩⟩, ⟨.polynomial 33, [89, 76, 12], ⟨239, true, (143319/500000)⟩⟩, ⟨.polynomial 34, [28, 6, 69], ⟨245, true, (167993/500000)⟩⟩, ⟨.polynomial 35, [84, 78, 15], ⟨259, true, (312593/1000000)⟩⟩, ⟨.polynomial 36, [82, 81, 11], ⟨127, true, (70361/200000)⟩⟩, ⟨.polynomial 37, [10, 76, 72], ⟨345, true, (301811/1000000)⟩⟩, ⟨.polynomial 38, [77, 22, 62], ⟨358, true, (11283/40000)⟩⟩, ⟨.polynomial 39, [30, 63, 60], ⟨158, true, (32981/100000)⟩⟩]
def state4 : List Endpoint := [⟨158, true, (32981/100000)⟩, ⟨358, true, (11283/40000)⟩, ⟨345, true, (301811/1000000)⟩, ⟨127, true, (70361/200000)⟩, ⟨259, true, (312593/1000000)⟩, ⟨245, true, (167993/500000)⟩, ⟨239, true, (143319/500000)⟩, ⟨58, true, (407957/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨158, true, (32981/100000)⟩, ⟨358, true, (11283/40000)⟩, ⟨345, true, (301811/1000000)⟩, ⟨127, true, (70361/200000)⟩, ⟨259, true, (312593/1000000)⟩, ⟨245, true, (167993/500000)⟩, ⟨239, true, (143319/500000)⟩, ⟨58, true, (407957/1000000)⟩, ⟨14, true, (418181/1000000)⟩, ⟨38, true, (285297/1000000)⟩, ⟨34, true, (338373/1000000)⟩, ⟨24, true, (334803/1000000)⟩, ⟨257, true, (122301/1000000)⟩, ⟨347, true, (115811/1000000)⟩, ⟨78, true, (41951/250000)⟩, ⟨17, true, (232181/1000000)⟩, ⟨369, true, (50319/500000)⟩, ⟨56, true, (141117/1000000)⟩, ⟨46, true, (60039/500000)⟩, ⟨149, true, (99033/1000000)⟩, ⟨139, true, (54909/500000)⟩, ⟨57, true, (147153/1000000)⟩, ⟨248, true, (27177/250000)⟩, ⟨247, true, (24137/200000)⟩, ⟨246, true, (4869/40000)⟩, ⟨234, true, (108011/1000000)⟩, ⟨158, false, (196235072879/250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5463177659/11000000000)⟩, ⟨349, false, (20550515423/25000000000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨345, false, (25532069711/50000000000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨125, false, (413764206491/500000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨13, false, (81297539141/125000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25743655491/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109840076979/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (101370544741/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 19, 22, 23, 26, 28, 32, 33, 34, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 64, 65, 67, 68, 71, 72, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 86, 89, 90, 92, 95, 96, 97, 98, 99, 102, 105, 107, 109, 110] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [8, 40], ⟨15, true, (136123/1000000)⟩⟩, ⟨.polynomial 41, [3], ⟨135, false, (698189/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [48, 67, 19, 78, 12, 27, 4], ⟨346, true, (8259/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [49, 68, 20, 79, 12, 71, 4], ⟨368, true, (72201/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [49, 67, 75, 80, 12, 71, 56], ⟨146, true, (373989/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [50, 68, 76, 81, 78, 28, 56], ⟨467, true, (19549/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [50, 3, 24, 80, 78, 26, 25], ⟨169, true, (1923/20000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [48, 3, 78, 81, 6, 66, 7], ⟨156, true, (225947/1000000)⟩⟩]
def state5 : List Endpoint := [⟨156, true, (225947/1000000)⟩, ⟨169, true, (1923/20000)⟩, ⟨467, true, (19549/200000)⟩, ⟨146, true, (373989/1000000)⟩, ⟨368, true, (72201/500000)⟩, ⟨346, true, (8259/50000)⟩, ⟨135, false, (698189/1000000)⟩, ⟨15, true, (136123/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [48, 63, 29, 81, 17, 68, 9], ⟨378, true, (72201/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [48, 62, 24, 82, 20, 76], ⟨247, true, (63803/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [46, 5, 74, 34, 76, 29], ⟨469, true, (310769/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [47, 6, 75, 35, 15, 65, 60], ⟨569, true, (23371/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [48, 65, 15, 2, 16, 66, 61], ⟨579, true, (116367/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [48, 2, 75, 37, 90, 21, 85], ⟨16, true, (127523/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [48, 6, 78, 79, 39, 16, 75], ⟨346, true, (41757/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [48, 3, 77, 80, 20, 81], ⟨246, true, (64427/500000)⟩⟩]
def state6 : List Endpoint := [⟨246, true, (64427/500000)⟩, ⟨346, true, (41757/250000)⟩, ⟨16, true, (127523/1000000)⟩, ⟨579, true, (116367/1000000)⟩, ⟨569, true, (23371/125000)⟩, ⟨469, true, (310769/1000000)⟩, ⟨247, true, (63803/500000)⟩, ⟨378, true, (72201/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [47, 71, 74, 29, 85, 0, 81], ⟨267, true, (99529/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [48, 72, 75, 30, 33, 6, 5], ⟨679, true, (158487/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [46, 66, 9, 76, 93, 25], ⟨57, true, (171301/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,4, true⟩, [47, 67, 10, 77, 50, 79], ⟨347, false, (75497/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [48, 68, 11, 78, 79, 20], ⟨157, true, (6133/40000)⟩⟩, ⟨.polynomial 42, [4, 15], ⟨124, true, (176031/250000)⟩⟩, ⟨.polynomial 43, [5, 16], ⟨249, true, (176031/250000)⟩⟩, ⟨.polynomial 44, [99, 41, 7], ⟨24, true, (85483/250000)⟩⟩]
def state7 : List Endpoint := [⟨24, true, (85483/250000)⟩, ⟨249, true, (176031/250000)⟩, ⟨124, true, (176031/250000)⟩, ⟨157, true, (6133/40000)⟩, ⟨347, false, (75497/250000)⟩, ⟨57, true, (171301/1000000)⟩, ⟨679, true, (158487/1000000)⟩, ⟨267, true, (99529/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 45, [98, 10, 81], ⟨13, true, (313523/1000000)⟩⟩, ⟨.polynomial 46, [99, 96, 21], ⟨38, true, (165201/500000)⟩⟩, ⟨.polynomial 47, [7, 40, 74], ⟨58, true, (86421/200000)⟩⟩, ⟨.polynomial 48, [17, 39, 82], ⟨245, true, (342907/1000000)⟩⟩, ⟨.polynomial 49, [93, 90, 16], ⟨259, true, (46621/125000)⟩⟩, ⟨.polynomial 50, [87, 20, 77], ⟨358, true, (165201/500000)⟩⟩, ⟨.polynomial 51, [24, 80, 12], ⟨469, true, (21827/62500)⟩⟩, ⟨.polynomial 52, [10, 79, 78], ⟨158, true, (13573/40000)⟩⟩]
def state8 : List Endpoint := [⟨158, true, (13573/40000)⟩, ⟨469, true, (21827/62500)⟩, ⟨358, true, (165201/500000)⟩, ⟨259, true, (46621/125000)⟩, ⟨245, true, (342907/1000000)⟩, ⟨58, true, (86421/200000)⟩, ⟨38, true, (165201/500000)⟩, ⟨13, true, (313523/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨158, true, (13573/40000)⟩, ⟨469, true, (21827/62500)⟩, ⟨358, true, (165201/500000)⟩, ⟨259, true, (46621/125000)⟩, ⟨245, true, (342907/1000000)⟩, ⟨58, true, (86421/200000)⟩, ⟨38, true, (165201/500000)⟩, ⟨13, true, (313523/1000000)⟩, ⟨24, true, (85483/250000)⟩, ⟨249, true, (176031/250000)⟩, ⟨124, true, (176031/250000)⟩, ⟨347, false, (75497/250000)⟩, ⟨267, true, (99529/1000000)⟩, ⟨346, true, (41757/250000)⟩, ⟨16, true, (127523/1000000)⟩, ⟨579, true, (116367/1000000)⟩, ⟨169, true, (1923/20000)⟩, ⟨467, true, (19549/200000)⟩, ⟨146, true, (373989/1000000)⟩, ⟨135, false, (698189/1000000)⟩, ⟨239, true, (143319/500000)⟩, ⟨14, true, (418181/1000000)⟩, ⟨149, true, (99033/1000000)⟩, ⟨248, true, (27177/250000)⟩, ⟨158, false, (196235072879/250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5463177659/11000000000)⟩, ⟨349, false, (20550515423/25000000000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨345, false, (25532069711/50000000000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨13, false, (81297539141/125000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25743655491/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (101370544741/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 17, 18, 19, 25, 26, 27, 30, 38, 40, 51, 54, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 96, 97, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 0, [62, 23, 60, 10, 30], ⟨234, true, (57183/500000)⟩⟩, ⟨.polynomial 1, [5, 58, 10, 60, 32], ⟨246, true, (130987/1000000)⟩⟩, ⟨.polynomial 3, [9, 4, 8, 57, 42], ⟨138, true, (61137/200000)⟩⟩, ⟨.polynomial 4, [65, 5, 63, 58, 28], ⟨235, true, (99753/500000)⟩⟩, ⟨.polynomial 5, [12, 53, 69, 14, 40], ⟨247, true, (64873/500000)⟩⟩, ⟨.polynomial 6, [4, 53, 15, 61, 33], ⟨248, true, (4473/40000)⟩⟩, ⟨.polynomial 7, [73, 50, 11, 60, 32], ⟨57, true, (175823/1000000)⟩⟩, ⟨.polynomial 8, [62, 51, 61, 7, 33], ⟨157, true, (77553/500000)⟩⟩]
def state9 : List Endpoint := [⟨157, true, (77553/500000)⟩, ⟨57, true, (175823/1000000)⟩, ⟨248, true, (4473/40000)⟩, ⟨247, true, (64873/500000)⟩, ⟨235, true, (99753/500000)⟩, ⟨138, true, (61137/200000)⟩, ⟨246, true, (130987/1000000)⟩, ⟨234, true, (57183/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 9, [77, 30, 72, 18, 44], ⟨129, true, (49809/500000)⟩⟩, ⟨.polynomial 10, [16, 57, 30, 6, 37], ⟨18, true, (123607/500000)⟩⟩, ⟨.polynomial 11, [17, 55, 74, 65, 45], ⟨139, true, (22951/200000)⟩⟩, ⟨.polynomial 12, [17, 59, 1, 67, 36], ⟨48, true, (166917/1000000)⟩⟩, ⟨.polynomial 13, [21, 57, 3, 62, 43], ⟨149, true, (100551/1000000)⟩⟩, ⟨.polynomial 16, [23, 76, 61, 81, 7, 27, 43], ⟨46, true, (31539/250000)⟩⟩, ⟨.polynomial 17, [69, 77, 14, 80, 16, 28, 39], ⟨56, true, (172707/1000000)⟩⟩, ⟨.polynomial 53, [11, 78, 74, 21, 76, 20, 56], ⟨356, true, (82447/500000)⟩⟩]
def state10 : List Endpoint := [⟨356, true, (82447/500000)⟩, ⟨56, true, (172707/1000000)⟩, ⟨46, true, (31539/250000)⟩, ⟨149, true, (100551/1000000)⟩, ⟨48, true, (166917/1000000)⟩, ⟨139, true, (22951/200000)⟩, ⟨18, true, (123607/500000)⟩, ⟨129, true, (49809/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 20, [69, 25, 32, 15, 5, 14, 49], ⟨369, true, (104707/1000000)⟩⟩, ⟨.polynomial 54, [17, 78, 14, 76, 19, 75, 36], ⟨268, true, (64963/500000)⟩⟩, ⟨.polynomial 22, [39, 72, 67, 85, 83, 73, 47], ⟨17, true, (257529/1000000)⟩⟩, ⟨.polynomial 23, [84, 21, 66, 86, 7, 73, 48], ⟨78, true, (182883/1000000)⟩⟩, ⟨.polynomial 24, [38, 74, 37, 75, 69, 4, 49], ⟨167, true, (38349/200000)⟩⟩, ⟨.polynomial 26, [88, 68, 23, 86, 27, 72, 55], ⟨347, true, (7937/62500)⟩⟩, ⟨.polynomial 55, [29, 69, 19, 87, 28, 71, 33], ⟨18, true, (292441/1000000)⟩⟩, ⟨.polynomial 27, [22, 38, 32, 77, 43, 74, 50], ⟨257, true, (3207/25000)⟩⟩]
def state11 : List Endpoint := [⟨257, true, (3207/25000)⟩, ⟨18, true, (292441/1000000)⟩, ⟨347, true, (7937/62500)⟩, ⟨167, true, (38349/200000)⟩, ⟨78, true, (182883/1000000)⟩, ⟨17, true, (257529/1000000)⟩, ⟨268, true, (64963/500000)⟩, ⟨369, true, (104707/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 28, [92, 10, 22], ⟨24, true, (350143/1000000)⟩⟩, ⟨.polynomial 29, [91, 11, 38], ⟨34, true, (48273/125000)⟩⟩, ⟨.polynomial 31, [91, 7, 75], ⟨14, true, (443529/1000000)⟩⟩, ⟨.polynomial 32, [20, 7, 71], ⟨58, true, (225853/500000)⟩⟩, ⟨.polynomial 33, [89, 85, 11], ⟨239, true, (290707/1000000)⟩⟩, ⟨.polynomial 34, [24, 5, 80], ⟨245, true, (175513/500000)⟩⟩, ⟨.polynomial 36, [88, 42, 9], ⟨127, true, (192137/500000)⟩⟩, ⟨.polynomial 37, [9, 85, 82], ⟨345, true, (9781/31250)⟩⟩]
def state12 : List Endpoint := [⟨345, true, (9781/31250)⟩, ⟨127, true, (192137/500000)⟩, ⟨245, true, (175513/500000)⟩, ⟨239, true, (290707/1000000)⟩, ⟨58, true, (225853/500000)⟩, ⟨14, true, (443529/1000000)⟩, ⟨34, true, (48273/125000)⟩, ⟨24, true, (350143/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 39, [24, 76, 75], ⟨158, true, (170553/500000)⟩⟩, ⟨.polynomial 41, [1], ⟨135, false, (21469/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [76, 93, 19, 102, 8, 33, 2], ⟨346, true, (177773/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [77, 94, 20, 103, 41, 95, 37], ⟨368, true, (31399/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [77, 18, 99, 104, 9, 46, 84], ⟨146, true, (391267/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [78, 19, 100, 105, 102, 32, 84], ⟨467, true, (49649/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [77, 91, 52, 104, 10, 40, 5], ⟨568, true, (174639/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [76, 90, 32, 104, 45, 95, 41], ⟨378, true, (31399/200000)⟩⟩]
def state13 : List Endpoint := [⟨378, true, (31399/200000)⟩, ⟨568, true, (174639/500000)⟩, ⟨467, true, (49649/500000)⟩, ⟨146, true, (391267/1000000)⟩, ⟨368, true, (31399/200000)⟩, ⟨346, true, (177773/1000000)⟩, ⟨135, false, (21469/31250)⟩, ⟨158, true, (170553/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨378, true, (31399/200000)⟩, ⟨568, true, (174639/500000)⟩, ⟨467, true, (49649/500000)⟩, ⟨146, true, (391267/1000000)⟩, ⟨368, true, (31399/200000)⟩, ⟨346, true, (177773/1000000)⟩, ⟨135, false, (21469/31250)⟩, ⟨158, true, (170553/500000)⟩, ⟨127, true, (192137/500000)⟩, ⟨245, true, (175513/500000)⟩, ⟨239, true, (290707/1000000)⟩, ⟨58, true, (225853/500000)⟩, ⟨14, true, (443529/1000000)⟩, ⟨24, true, (350143/1000000)⟩, ⟨257, true, (3207/25000)⟩, ⟨18, true, (292441/1000000)⟩, ⟨347, true, (7937/62500)⟩, ⟨167, true, (38349/200000)⟩, ⟨78, true, (182883/1000000)⟩, ⟨17, true, (257529/1000000)⟩, ⟨369, true, (104707/1000000)⟩, ⟨149, true, (100551/1000000)⟩, ⟨248, true, (4473/40000)⟩, ⟨246, true, (130987/1000000)⟩, ⟨469, true, (21827/62500)⟩, ⟨259, true, (46621/125000)⟩, ⟨249, true, (176031/250000)⟩, ⟨124, true, (176031/250000)⟩, ⟨347, false, (75497/250000)⟩, ⟨158, false, (196235072879/250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5463177659/11000000000)⟩, ⟨349, false, (20550515423/25000000000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨345, false, (25532069711/50000000000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨13, false, (81297539141/125000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25743655491/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (101370544741/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 23, 27, 34, 38, 41, 43, 49, 50, 51, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [41, 54, 19, 70, 13, 27], ⟨247, true, (26153/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [39, 4, 64, 24, 26, 56, 51], ⟨569, true, (109169/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [40, 56, 10, 1, 27, 57, 52], ⟨579, true, (122791/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [40, 27, 65, 26, 77, 15, 72], ⟨16, true, (65107/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [40, 2, 66, 68, 13, 30], ⟨246, true, (132003/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [41, 3, 67, 69, 43, 62, 26], ⟨146, false, (313307/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [40, 62, 65, 22, 72, 1, 70], ⟨267, true, (100103/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [41, 63, 66, 23, 27, 31, 5], ⟨679, true, (177499/1000000)⟩⟩]
def state14 : List Endpoint := [⟨679, true, (177499/1000000)⟩, ⟨267, true, (100103/1000000)⟩, ⟨146, false, (313307/500000)⟩, ⟨246, true, (132003/1000000)⟩, ⟨16, true, (65107/500000)⟩, ⟨579, true, (122791/1000000)⟩, ⟨569, true, (109169/500000)⟩, ⟨247, true, (26153/200000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [39, 57, 8, 67, 80, 19], ⟨57, true, (179493/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [40, 58, 9, 68, 69, 16], ⟨157, true, (1943/12500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 27, 12, 64, 37, 5], ⟨247, true, (32793/250000)⟩⟩, ⟨.polynomial 42, [4, 13], ⟨124, true, (706251/1000000)⟩⟩, ⟨.polynomial 43, [5, 14], ⟨249, true, (706251/1000000)⟩⟩, ⟨.polynomial 45, [84, 9, 71], ⟨13, true, (158107/500000)⟩⟩, ⟨.polynomial 46, [85, 82, 18], ⟨38, true, (68599/200000)⟩⟩, ⟨.polynomial 47, [6, 33, 64], ⟨58, true, (28461/62500)⟩⟩]
def state15 : List Endpoint := [⟨58, true, (28461/62500)⟩, ⟨38, true, (68599/200000)⟩, ⟨13, true, (158107/500000)⟩, ⟨249, true, (706251/1000000)⟩, ⟨124, true, (706251/1000000)⟩, ⟨247, true, (32793/250000)⟩, ⟨157, true, (1943/12500)⟩, ⟨57, true, (179493/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 48, [5, 30, 72], ⟨245, true, (88113/250000)⟩⟩, ⟨.polynomial 49, [81, 79, 15], ⟨259, true, (202169/500000)⟩⟩, ⟨.polynomial 50, [77, 18, 67], ⟨358, true, (68599/200000)⟩⟩, ⟨.polynomial 51, [21, 70, 11], ⟨469, true, (369797/1000000)⟩⟩, ⟨.polynomial 52, [10, 69, 68], ⟨158, true, (1067/3125)⟩⟩, ⟨.polynomial 0, [88, 43, 86, 9, 56], ⟨234, true, (2891/25000)⟩⟩, ⟨.polynomial 1, [5, 84, 9, 86, 58], ⟨246, true, (132447/1000000)⟩⟩, ⟨.polynomial 3, [9, 4, 8, 83, 68], ⟨138, true, (199/625)⟩⟩]
def state16 : List Endpoint := [⟨138, true, (199/625)⟩, ⟨246, true, (132447/1000000)⟩, ⟨234, true, (2891/25000)⟩, ⟨158, true, (1067/3125)⟩, ⟨469, true, (369797/1000000)⟩, ⟨358, true, (68599/200000)⟩, ⟨259, true, (202169/500000)⟩, ⟨245, true, (88113/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 4, [91, 5, 89, 84, 54], ⟨235, true, (204597/1000000)⟩⟩, ⟨.polynomial 6, [3, 78, 13, 86, 58], ⟨248, true, (112461/1000000)⟩⟩, ⟨.polynomial 56, [14, 28, 3, 80, 20], ⟨247, true, (5263/40000)⟩⟩, ⟨.polynomial 7, [99, 76, 11, 86, 58], ⟨57, true, (9009/50000)⟩⟩, ⟨.polynomial 8, [88, 77, 87, 7, 59], ⟨157, true, (77751/500000)⟩⟩, ⟨.polynomial 9, [103, 50, 98, 17, 70], ⟨129, true, (10007/100000)⟩⟩, ⟨.polynomial 12, [15, 83, 45, 91, 60], ⟨48, true, (35621/200000)⟩⟩, ⟨.polynomial 13, [18, 81, 1, 86, 67], ⟨149, true, (100873/1000000)⟩⟩]
def state17 : List Endpoint := [⟨149, true, (100873/1000000)⟩, ⟨48, true, (35621/200000)⟩, ⟨129, true, (10007/100000)⟩, ⟨157, true, (77751/500000)⟩, ⟨57, true, (9009/50000)⟩, ⟨247, true, (5263/40000)⟩, ⟨248, true, (112461/1000000)⟩, ⟨235, true, (204597/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 16, [20, 100, 85, 105, 6, 28, 67], ⟨46, true, (2537/20000)⟩⟩, ⟨.polynomial 17, [93, 101, 12, 104, 14, 29, 63], ⟨56, true, (176657/1000000)⟩⟩, ⟨.polynomial 53, [9, 102, 98, 19, 100, 18, 80], ⟨356, true, (85957/500000)⟩⟩, ⟨.polynomial 54, [14, 101, 11, 99, 16, 98, 41], ⟨268, true, (135753/1000000)⟩⟩, ⟨.polynomial 22, [48, 95, 90, 108, 106, 96, 70], ⟨17, true, (52429/200000)⟩⟩, ⟨.polynomial 23, [107, 18, 89, 109, 6, 96, 71], ⟨78, true, (93607/500000)⟩⟩, ⟨.polynomial 24, [41, 97, 40, 98, 92, 3, 72], ⟨167, true, (98829/500000)⟩⟩, ⟨.polynomial 57, [7, 105, 9, 44, 26, 97, 77], ⟨369, true, (53121/500000)⟩⟩]
def state18 : List Endpoint := [⟨369, true, (53121/500000)⟩, ⟨167, true, (98829/500000)⟩, ⟨78, true, (93607/500000)⟩, ⟨17, true, (52429/200000)⟩, ⟨268, true, (135753/1000000)⟩, ⟨356, true, (85957/500000)⟩, ⟨56, true, (176657/1000000)⟩, ⟨46, true, (2537/20000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨369, true, (53121/500000)⟩, ⟨167, true, (98829/500000)⟩, ⟨78, true, (93607/500000)⟩, ⟨17, true, (52429/200000)⟩, ⟨268, true, (135753/1000000)⟩, ⟨56, true, (176657/1000000)⟩, ⟨46, true, (2537/20000)⟩, ⟨149, true, (100873/1000000)⟩, ⟨157, true, (77751/500000)⟩, ⟨57, true, (9009/50000)⟩, ⟨247, true, (5263/40000)⟩, ⟨248, true, (112461/1000000)⟩, ⟨138, true, (199/625)⟩, ⟨246, true, (132447/1000000)⟩, ⟨234, true, (2891/25000)⟩, ⟨469, true, (369797/1000000)⟩, ⟨358, true, (68599/200000)⟩, ⟨259, true, (202169/500000)⟩, ⟨38, true, (68599/200000)⟩, ⟨13, true, (158107/500000)⟩, ⟨249, true, (706251/1000000)⟩, ⟨124, true, (706251/1000000)⟩, ⟨267, true, (100103/1000000)⟩, ⟨16, true, (65107/500000)⟩, ⟨579, true, (122791/1000000)⟩, ⟨568, true, (174639/500000)⟩, ⟨346, true, (177773/1000000)⟩, ⟨239, true, (290707/1000000)⟩, ⟨347, false, (75497/250000)⟩, ⟨158, false, (196235072879/250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5463177659/11000000000)⟩, ⟨349, false, (20550515423/25000000000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨345, false, (25532069711/50000000000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨13, false, (81297539141/125000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25743655491/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (101370544741/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 6, 7, 8, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 25, 26, 27, 28, 33, 36, 37, 41, 45, 50, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 26, [72, 52, 16, 70, 18, 56, 39], ⟨347, true, (129731/1000000)⟩⟩, ⟨.polynomial 55, [20, 53, 13, 71, 19, 55, 29], ⟨18, true, (301063/1000000)⟩⟩, ⟨.polynomial 27, [16, 26, 22, 61, 29, 58, 34], ⟨257, true, (26013/200000)⟩⟩, ⟨.polynomial 29, [74, 9, 29], ⟨34, true, (397623/1000000)⟩⟩, ⟨.polynomial 31, [74, 7, 58], ⟨14, true, (89629/200000)⟩⟩, ⟨.polynomial 32, [14, 7, 54], ⟨58, true, (230197/500000)⟩⟩, ⟨.polynomial 33, [72, 68, 6], ⟨239, true, (146121/500000)⟩⟩, ⟨.polynomial 34, [17, 4, 63], ⟨245, true, (4433/12500)⟩⟩]
def state19 : List Endpoint := [⟨245, true, (4433/12500)⟩, ⟨239, true, (146121/500000)⟩, ⟨58, true, (230197/500000)⟩, ⟨14, true, (89629/200000)⟩, ⟨34, true, (397623/1000000)⟩, ⟨257, true, (26013/200000)⟩, ⟨18, true, (301063/1000000)⟩, ⟨347, true, (129731/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 36, [71, 30, 9], ⟨127, true, (390761/1000000)⟩⟩, ⟨.polynomial 37, [8, 68, 65], ⟨345, true, (315731/1000000)⟩⟩, ⟨.polynomial 39, [18, 59, 58], ⟨158, true, (170751/500000)⟩⟩, ⟨.polynomial 58, [36, 42], ⟨356, true, (44927/250000)⟩⟩, ⟨.polynomial 41, [2], ⟨135, false, (684269/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [60, 77, 18, 86, 9, 27, 3], ⟨346, true, (36123/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [61, 78, 19, 87, 32, 79, 30], ⟨368, true, (160389/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [61, 19, 83, 88, 10, 36, 68], ⟨146, true, (394553/1000000)⟩⟩]
def state20 : List Endpoint := [⟨146, true, (394553/1000000)⟩, ⟨368, true, (160389/1000000)⟩, ⟨346, true, (36123/200000)⟩, ⟨135, false, (684269/1000000)⟩, ⟨356, true, (44927/250000)⟩, ⟨158, true, (170751/500000)⟩, ⟨345, true, (315731/1000000)⟩, ⟨127, true, (390761/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [62, 20, 84, 89, 86, 26, 68], ⟨467, true, (99611/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [61, 75, 40, 88, 11, 33, 6], ⟨568, true, (358801/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [60, 74, 27, 88, 36, 79, 34], ⟨378, true, (160389/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [57, 3, 82, 32, 36, 74, 69], ⟨569, true, (233553/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [58, 74, 11, 30, 37, 75, 70], ⟨579, true, (126129/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [58, 36, 83, 34, 95, 16, 90], ⟨16, true, (8169/62500)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [58, 2, 84, 86, 14, 42], ⟨246, true, (132721/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [59, 3, 85, 87, 61, 80, 30], ⟨146, false, (626573/1000000)⟩⟩]
def state21 : List Endpoint := [⟨146, false, (626573/1000000)⟩, ⟨246, true, (132721/1000000)⟩, ⟨16, true, (8169/62500)⟩, ⟨579, true, (126129/1000000)⟩, ⟨569, true, (233553/1000000)⟩, ⟨378, true, (160389/1000000)⟩, ⟨568, true, (358801/1000000)⟩, ⟨467, true, (99611/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [58, 80, 83, 23, 24, 39, 4], ⟨679, true, (37317/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [56, 74, 6, 84, 97, 19], ⟨57, true, (566/3125)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [57, 75, 7, 85, 92, 90, 30], ⟨267, true, (20201/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [58, 76, 8, 86, 87, 16], ⟨157, true, (77757/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 29, 11, 82, 49, 5], ⟨247, true, (131977/1000000)⟩⟩, ⟨.polynomial 42, [2, 12], ⟨124, true, (353733/500000)⟩⟩, ⟨.polynomial 43, [3, 13], ⟨249, true, (353733/500000)⟩⟩, ⟨.polynomial 45, [102, 9, 89], ⟨13, true, (9897/31250)⟩⟩]
def state22 : List Endpoint := [⟨13, true, (9897/31250)⟩, ⟨249, true, (353733/500000)⟩, ⟨124, true, (353733/500000)⟩, ⟨247, true, (131977/1000000)⟩, ⟨157, true, (77757/500000)⟩, ⟨267, true, (20201/200000)⟩, ⟨57, true, (566/3125)⟩, ⟨679, true, (37317/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨13, true, (9897/31250)⟩, ⟨249, true, (353733/500000)⟩, ⟨124, true, (353733/500000)⟩, ⟨247, true, (131977/1000000)⟩, ⟨157, true, (77757/500000)⟩, ⟨267, true, (20201/200000)⟩, ⟨57, true, (566/3125)⟩, ⟨679, true, (37317/200000)⟩, ⟨146, false, (626573/1000000)⟩, ⟨16, true, (8169/62500)⟩, ⟨579, true, (126129/1000000)⟩, ⟨569, true, (233553/1000000)⟩, ⟨378, true, (160389/1000000)⟩, ⟨568, true, (358801/1000000)⟩, ⟨467, true, (99611/1000000)⟩, ⟨146, true, (394553/1000000)⟩, ⟨368, true, (160389/1000000)⟩, ⟨346, true, (36123/200000)⟩, ⟨135, false, (684269/1000000)⟩, ⟨356, true, (44927/250000)⟩, ⟨239, true, (146121/500000)⟩, ⟨14, true, (89629/200000)⟩, ⟨257, true, (26013/200000)⟩, ⟨18, true, (301063/1000000)⟩, ⟨78, true, (93607/500000)⟩, ⟨149, true, (100873/1000000)⟩, ⟨248, true, (112461/1000000)⟩, ⟨347, false, (75497/250000)⟩, ⟨158, false, (196235072879/250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5463177659/11000000000)⟩, ⟨349, false, (20550515423/25000000000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨345, false, (25532069711/50000000000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨13, false, (81297539141/125000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25743655491/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (101370544741/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 25, 27, 29, 30, 34, 39, 43, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 46, [70, 67, 16], ⟨38, true, (346389/1000000)⟩⟩, ⟨.polynomial 47, [7, 25, 49], ⟨58, true, (230667/500000)⟩⟩, ⟨.polynomial 48, [5, 24, 57], ⟨245, true, (177521/500000)⟩⟩, ⟨.polynomial 49, [66, 64, 14], ⟨259, true, (419553/1000000)⟩⟩, ⟨.polynomial 50, [62, 16, 52], ⟨358, true, (346389/1000000)⟩⟩, ⟨.polynomial 51, [19, 55, 12], ⟨469, true, (94799/250000)⟩⟩, ⟨.polynomial 52, [10, 54, 53], ⟨158, true, (170757/500000)⟩⟩, ⟨.polynomial 0, [73, 33, 71, 9, 41], ⟨234, true, (115987/1000000)⟩⟩]
def state23 : List Endpoint := [⟨234, true, (115987/1000000)⟩, ⟨158, true, (170757/500000)⟩, ⟨469, true, (94799/250000)⟩, ⟨358, true, (346389/1000000)⟩, ⟨259, true, (419553/1000000)⟩, ⟨245, true, (177521/500000)⟩, ⟨58, true, (230667/500000)⟩, ⟨38, true, (346389/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 1, [5, 69, 9, 71, 43], ⟨246, true, (132923/1000000)⟩⟩, ⟨.polynomial 3, [9, 4, 8, 68, 53], ⟨138, true, (160873/500000)⟩⟩, ⟨.polynomial 6, [2, 62, 12, 70, 42], ⟨248, true, (112701/1000000)⟩⟩, ⟨.polynomial 56, [13, 25, 2, 64, 19], ⟨247, true, (661/5000)⟩⟩, ⟨.polynomial 7, [83, 60, 10, 70, 42], ⟨57, true, (11331/62500)⟩⟩, ⟨.polynomial 8, [72, 61, 71, 6, 43], ⟨157, true, (38879/250000)⟩⟩, ⟨.polynomial 9, [87, 39, 82, 16, 54], ⟨129, true, (100261/1000000)⟩⟩, ⟨.polynomial 12, [14, 67, 38, 75, 44], ⟨48, true, (180639/1000000)⟩⟩]
def state24 : List Endpoint := [⟨48, true, (180639/1000000)⟩, ⟨129, true, (100261/1000000)⟩, ⟨157, true, (38879/250000)⟩, ⟨57, true, (11331/62500)⟩, ⟨247, true, (661/5000)⟩, ⟨248, true, (112701/1000000)⟩, ⟨138, true, (160873/500000)⟩, ⟨246, true, (132923/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 13, [17, 65, 1, 70, 51], ⟨149, true, (101049/1000000)⟩⟩, ⟨.polynomial 16, [19, 84, 69, 89, 6, 26, 51], ⟨46, true, (127089/1000000)⟩⟩, ⟨.polynomial 17, [77, 85, 11, 88, 13, 27, 47], ⟨56, true, (177553/1000000)⟩⟩, ⟨.polynomial 54, [12, 84, 9, 82, 14, 81, 37], ⟨268, true, (68611/500000)⟩⟩, ⟨.polynomial 22, [41, 78, 73, 91, 89, 79, 53], ⟨17, true, (131493/500000)⟩⟩, ⟨.polynomial 23, [90, 16, 72, 92, 5, 79, 54], ⟨78, true, (94147/500000)⟩⟩, ⟨.polynomial 24, [37, 80, 36, 81, 75, 41, 55], ⟨167, true, (24997/125000)⟩⟩, ⟨.polynomial 57, [6, 88, 8, 40, 24, 80, 60], ⟨369, true, (21351/200000)⟩⟩]
def state25 : List Endpoint := [⟨369, true, (21351/200000)⟩, ⟨167, true, (24997/125000)⟩, ⟨78, true, (94147/500000)⟩, ⟨17, true, (131493/500000)⟩, ⟨268, true, (68611/500000)⟩, ⟨56, true, (177553/1000000)⟩, ⟨46, true, (127089/1000000)⟩, ⟨149, true, (101049/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 26, [95, 75, 19, 93, 23, 79, 62], ⟨347, true, (130469/1000000)⟩⟩, ⟨.polynomial 55, [25, 76, 15, 94, 24, 78, 52], ⟨18, true, (30329/100000)⟩⟩, ⟨.polynomial 27, [18, 36, 27, 84, 46, 81, 57], ⟨257, true, (130899/1000000)⟩⟩, ⟨.polynomial 29, [97, 9, 44], ⟨34, true, (6261/15625)⟩⟩, ⟨.polynomial 31, [97, 7, 81], ⟨14, true, (224493/500000)⟩⟩, ⟨.polynomial 32, [16, 7, 77], ⟨58, true, (46259/100000)⟩⟩, ⟨.polynomial 33, [95, 91, 6], ⟨239, true, (58551/200000)⟩⟩, ⟨.polynomial 34, [19, 4, 86], ⟨245, true, (356099/1000000)⟩⟩]
def state26 : List Endpoint := [⟨245, true, (356099/1000000)⟩, ⟨239, true, (58551/200000)⟩, ⟨58, true, (46259/100000)⟩, ⟨14, true, (224493/500000)⟩, ⟨34, true, (6261/15625)⟩, ⟨257, true, (130899/1000000)⟩, ⟨18, true, (30329/100000)⟩, ⟨347, true, (130469/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 36, [94, 37, 9], ⟨127, true, (393981/1000000)⟩⟩, ⟨.polynomial 37, [8, 91, 88], ⟨345, true, (316469/1000000)⟩⟩, ⟨.polynomial 39, [20, 82, 81], ⟨158, true, (85379/250000)⟩⟩, ⟨.polynomial 58, [48, 65], ⟨356, true, (5769/31250)⟩⟩, ⟨.polynomial 41, [2], ⟨135, false, (683531/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [83, 100, 18, 109, 9, 29, 3], ⟨346, true, (181383/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [84, 101, 19, 110, 37, 102, 33], ⟨368, true, (20163/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [84, 19, 106, 111, 10, 41, 91], ⟨146, true, (49429/125000)⟩⟩]
def state27 : List Endpoint := [⟨146, true, (49429/125000)⟩, ⟨368, true, (20163/125000)⟩, ⟨346, true, (181383/1000000)⟩, ⟨135, false, (683531/1000000)⟩, ⟨356, true, (5769/31250)⟩, ⟨158, true, (85379/250000)⟩, ⟨345, true, (316469/1000000)⟩, ⟨127, true, (393981/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨146, true, (49429/125000)⟩, ⟨368, true, (20163/125000)⟩, ⟨346, true, (181383/1000000)⟩, ⟨135, false, (683531/1000000)⟩, ⟨356, true, (5769/31250)⟩, ⟨158, true, (85379/250000)⟩, ⟨127, true, (393981/1000000)⟩, ⟨245, true, (356099/1000000)⟩, ⟨239, true, (58551/200000)⟩, ⟨58, true, (46259/100000)⟩, ⟨14, true, (224493/500000)⟩, ⟨257, true, (130899/1000000)⟩, ⟨18, true, (30329/100000)⟩, ⟨347, true, (130469/1000000)⟩, ⟨369, true, (21351/200000)⟩, ⟨167, true, (24997/125000)⟩, ⟨78, true, (94147/500000)⟩, ⟨268, true, (68611/500000)⟩, ⟨149, true, (101049/1000000)⟩, ⟨57, true, (11331/62500)⟩, ⟨247, true, (661/5000)⟩, ⟨248, true, (112701/1000000)⟩, ⟨246, true, (132923/1000000)⟩, ⟨469, true, (94799/250000)⟩, ⟨358, true, (346389/1000000)⟩, ⟨259, true, (419553/1000000)⟩, ⟨38, true, (346389/1000000)⟩, ⟨249, true, (353733/500000)⟩, ⟨124, true, (353733/500000)⟩, ⟨16, true, (8169/62500)⟩, ⟨347, false, (75497/250000)⟩, ⟨158, false, (196235072879/250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5463177659/11000000000)⟩, ⟨349, false, (20550515423/25000000000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨345, false, (25532069711/50000000000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨13, false, (81297539141/125000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25743655491/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (101370544741/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 23, 27, 28, 29, 31, 34, 35, 36, 39, 41, 42, 49, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [48, 17, 70, 75, 72, 20, 54], ⟨467, true, (99719/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [47, 61, 30, 74, 10, 25, 6], ⟨568, true, (5622/15625)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [46, 60, 21, 74, 28, 65, 26], ⟨378, true, (20163/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [43, 3, 68, 25, 28, 60, 55], ⟨569, true, (963/4000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [44, 60, 10, 24, 29, 61, 56], ⟨579, true, (31937/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [44, 28, 69, 27, 81, 15, 76], ⟨16, true, (65397/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [44, 2, 70, 72, 13, 33], ⟨246, true, (26611/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [45, 3, 71, 73, 47, 66, 25], ⟨146, false, (626551/1000000)⟩⟩]
def state28 : List Endpoint := [⟨146, false, (626551/1000000)⟩, ⟨246, true, (26611/200000)⟩, ⟨16, true, (65397/500000)⟩, ⟨579, true, (31937/250000)⟩, ⟨569, true, (963/4000)⟩, ⟨378, true, (20163/125000)⟩, ⟨568, true, (5622/15625)⟩, ⟨467, true, (99719/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [44, 66, 69, 21, 22, 31, 4], ⟨679, true, (11913/62500)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [42, 60, 6, 70, 83, 18], ⟨57, true, (181531/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [43, 61, 7, 71, 78, 76, 27], ⟨267, true, (633/6250)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [44, 62, 8, 72, 73, 16], ⟨157, true, (155517/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 27, 11, 68, 40, 5], ⟨247, true, (66173/500000)⟩⟩, ⟨.polynomial 42, [2, 12], ⟨124, true, (707849/1000000)⟩⟩, ⟨.polynomial 43, [3, 13], ⟨249, true, (707849/1000000)⟩⟩, ⟨.polynomial 45, [88, 9, 75], ⟨13, true, (158397/500000)⟩⟩]
def state29 : List Endpoint := [⟨13, true, (158397/500000)⟩, ⟨249, true, (707849/1000000)⟩, ⟨124, true, (707849/1000000)⟩, ⟨247, true, (66173/500000)⟩, ⟨157, true, (155517/1000000)⟩, ⟨267, true, (633/6250)⟩, ⟨57, true, (181531/1000000)⟩, ⟨679, true, (11913/62500)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 46, [89, 86, 17], ⟨38, true, (43413/125000)⟩⟩, ⟨.polynomial 47, [7, 33, 68], ⟨58, true, (18513/40000)⟩⟩, ⟨.polynomial 48, [5, 29, 76], ⟨245, true, (71249/200000)⟩⟩, ⟨.polynomial 49, [85, 83, 15], ⟨259, true, (1707/4000)⟩⟩, ⟨.polynomial 50, [81, 17, 71], ⟨358, true, (43413/125000)⟩⟩, ⟨.polynomial 51, [20, 74, 12], ⟨469, true, (383327/1000000)⟩⟩, ⟨.polynomial 52, [10, 73, 72], ⟨158, true, (341517/1000000)⟩⟩, ⟨.polynomial 0, [92, 44, 90, 9, 60], ⟨234, true, (116109/1000000)⟩⟩]
def state30 : List Endpoint := [⟨234, true, (116109/1000000)⟩, ⟨158, true, (341517/1000000)⟩, ⟨469, true, (383327/1000000)⟩, ⟨358, true, (43413/125000)⟩, ⟨259, true, (1707/4000)⟩, ⟨245, true, (71249/200000)⟩, ⟨58, true, (18513/40000)⟩, ⟨38, true, (43413/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 1, [5, 88, 9, 90, 62], ⟨246, true, (133121/1000000)⟩⟩, ⟨.polynomial 3, [9, 4, 8, 87, 72], ⟨138, true, (40329/125000)⟩⟩, ⟨.polynomial 6, [2, 81, 12, 89, 61], ⟨248, true, (112781/1000000)⟩⟩, ⟨.polynomial 56, [13, 26, 2, 83, 19], ⟨247, true, (132417/1000000)⟩⟩, ⟨.polynomial 7, [102, 79, 10, 89, 61], ⟨57, true, (7263/40000)⟩⟩, ⟨.polynomial 9, [105, 47, 100, 15, 72], ⟨129, true, (10033/100000)⟩⟩, ⟨.polynomial 11, [14, 82, 101, 92, 72], ⟨139, true, (115223/1000000)⟩⟩, ⟨.polynomial 59, [5, 83, 0, 8, 34], ⟨189, true, (50733/500000)⟩⟩]
def state31 : List Endpoint := [⟨189, true, (50733/500000)⟩, ⟨139, true, (115223/1000000)⟩, ⟨129, true, (10033/100000)⟩, ⟨57, true, (7263/40000)⟩, ⟨247, true, (132417/1000000)⟩, ⟨248, true, (112781/1000000)⟩, ⟨138, true, (40329/125000)⟩, ⟨246, true, (133121/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨189, true, (50733/500000)⟩, ⟨139, true, (115223/1000000)⟩, ⟨129, true, (10033/100000)⟩, ⟨57, true, (7263/40000)⟩, ⟨247, true, (132417/1000000)⟩, ⟨248, true, (112781/1000000)⟩, ⟨138, true, (40329/125000)⟩, ⟨246, true, (133121/1000000)⟩, ⟨234, true, (116109/1000000)⟩, ⟨158, true, (341517/1000000)⟩, ⟨469, true, (383327/1000000)⟩, ⟨358, true, (43413/125000)⟩, ⟨259, true, (1707/4000)⟩, ⟨38, true, (43413/125000)⟩, ⟨13, true, (158397/500000)⟩, ⟨249, true, (707849/1000000)⟩, ⟨124, true, (707849/1000000)⟩, ⟨157, true, (155517/1000000)⟩, ⟨267, true, (633/6250)⟩, ⟨16, true, (65397/500000)⟩, ⟨579, true, (31937/250000)⟩, ⟨568, true, (5622/15625)⟩, ⟨467, true, (99719/1000000)⟩, ⟨146, true, (49429/125000)⟩, ⟨346, true, (181383/1000000)⟩, ⟨135, false, (683531/1000000)⟩, ⟨356, true, (5769/31250)⟩, ⟨239, true, (58551/200000)⟩, ⟨14, true, (224493/500000)⟩, ⟨18, true, (30329/100000)⟩, ⟨347, false, (75497/250000)⟩, ⟨158, false, (196235072879/250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5463177659/11000000000)⟩, ⟨349, false, (20550515423/25000000000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨345, false, (25532069711/50000000000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨13, false, (81297539141/125000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25743655491/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (101370544741/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 20, 21, 26, 27, 30, 31, 32, 34, 35, 36, 40, 42, 44, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 12, [13, 54, 29, 62, 32], ⟨48, true, (181309/1000000)⟩⟩, ⟨.polynomial 13, [16, 52, 3, 57, 39], ⟨149, true, (50553/500000)⟩⟩, ⟨.polynomial 16, [18, 71, 56, 76, 7, 21, 39], ⟨46, true, (31789/250000)⟩⟩, ⟨.polynomial 17, [64, 72, 12, 75, 14, 22, 35], ⟨56, true, (44443/250000)⟩⟩, ⟨.polynomial 54, [13, 71, 10, 69, 15, 68, 29], ⟨268, true, (8601/62500)⟩⟩, ⟨.polynomial 22, [33, 65, 60, 78, 76, 66, 41], ⟨17, true, (263139/1000000)⟩⟩, ⟨.polynomial 23, [77, 17, 59, 79, 5, 66, 42], ⟨78, true, (188583/1000000)⟩⟩, ⟨.polynomial 24, [30, 67, 29, 68, 62, 33, 43], ⟨167, true, (201131/1000000)⟩⟩]
def state32 : List Endpoint := [⟨167, true, (201131/1000000)⟩, ⟨78, true, (188583/1000000)⟩, ⟨17, true, (263139/1000000)⟩, ⟨268, true, (8601/62500)⟩, ⟨56, true, (44443/250000)⟩, ⟨46, true, (31789/250000)⟩, ⟨149, true, (50553/500000)⟩, ⟨48, true, (181309/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 57, [6, 75, 10, 32, 23, 67, 48], ⟨369, true, (13363/125000)⟩⟩, ⟨.polynomial 26, [82, 62, 20, 80, 22, 66, 50], ⟨347, true, (32667/250000)⟩⟩, ⟨.polynomial 55, [24, 63, 16, 81, 23, 65, 40], ⟨18, true, (4748/15625)⟩⟩, ⟨.polynomial 27, [19, 31, 26, 71, 38, 68, 45], ⟨257, true, (8203/62500)⟩⟩, ⟨.polynomial 29, [84, 9, 36], ⟨34, true, (401539/1000000)⟩⟩, ⟨.polynomial 31, [84, 7, 68], ⟨14, true, (449139/1000000)⟩⟩, ⟨.polynomial 32, [17, 7, 64], ⟨58, true, (231579/500000)⟩⟩, ⟨.polynomial 33, [82, 78, 6], ⟨239, true, (36613/125000)⟩⟩]
def state33 : List Endpoint := [⟨239, true, (36613/125000)⟩, ⟨58, true, (231579/500000)⟩, ⟨14, true, (449139/1000000)⟩, ⟨34, true, (401539/1000000)⟩, ⟨257, true, (8203/62500)⟩, ⟨18, true, (4748/15625)⟩, ⟨347, true, (32667/250000)⟩, ⟨369, true, (13363/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 34, [20, 4, 73], ⟨245, true, (71333/200000)⟩⟩, ⟨.polynomial 36, [81, 35, 9], ⟨127, true, (395411/1000000)⟩⟩, ⟨.polynomial 37, [8, 78, 75], ⟨345, true, (79167/250000)⟩⟩, ⟨.polynomial 58, [40, 52], ⟨356, true, (92563/500000)⟩⟩, ⟨.polynomial 41, [1], ⟨135, false, (170833/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [69, 86, 17, 95, 8, 29, 2], ⟨346, true, (181611/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [70, 87, 18, 96, 35, 88, 33], ⟨368, true, (161551/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [70, 18, 92, 97, 9, 39, 77], ⟨146, true, (19783/50000)⟩⟩]
def state34 : List Endpoint := [⟨146, true, (19783/50000)⟩, ⟨368, true, (161551/1000000)⟩, ⟨346, true, (181611/1000000)⟩, ⟨135, false, (170833/250000)⟩, ⟨356, true, (92563/500000)⟩, ⟨345, true, (79167/250000)⟩, ⟨127, true, (395411/1000000)⟩, ⟨245, true, (71333/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [71, 19, 93, 98, 95, 28, 77], ⟨467, true, (24939/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [70, 84, 44, 97, 10, 36, 34], ⟨568, true, (180037/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [70, 3, 95, 98, 96, 27, 26], ⟨169, true, (98043/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [70, 84, 30, 98, 40, 89, 38], ⟨378, true, (161551/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [68, 4, 92, 35, 40, 84, 79], ⟨569, true, (122047/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [69, 84, 11, 33, 41, 85, 80], ⟨579, true, (64257/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [69, 40, 93, 37, 105, 16, 100], ⟨16, true, (13081/100000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [69, 2, 94, 96, 14, 46], ⟨246, true, (66587/500000)⟩⟩]
def state35 : List Endpoint := [⟨246, true, (66587/500000)⟩, ⟨16, true, (13081/100000)⟩, ⟨579, true, (64257/500000)⟩, ⟨569, true, (122047/500000)⟩, ⟨378, true, (161551/1000000)⟩, ⟨169, true, (98043/1000000)⟩, ⟨568, true, (180037/500000)⟩, ⟨467, true, (24939/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨246, true, (66587/500000)⟩, ⟨16, true, (13081/100000)⟩, ⟨579, true, (64257/500000)⟩, ⟨569, true, (122047/500000)⟩, ⟨378, true, (161551/1000000)⟩, ⟨169, true, (98043/1000000)⟩, ⟨568, true, (180037/500000)⟩, ⟨467, true, (24939/250000)⟩, ⟨146, true, (19783/50000)⟩, ⟨368, true, (161551/1000000)⟩, ⟨346, true, (181611/1000000)⟩, ⟨135, false, (170833/250000)⟩, ⟨356, true, (92563/500000)⟩, ⟨239, true, (36613/125000)⟩, ⟨58, true, (231579/500000)⟩, ⟨14, true, (449139/1000000)⟩, ⟨257, true, (8203/62500)⟩, ⟨18, true, (4748/15625)⟩, ⟨347, true, (32667/250000)⟩, ⟨369, true, (13363/125000)⟩, ⟨167, true, (201131/1000000)⟩, ⟨78, true, (188583/1000000)⟩, ⟨268, true, (8601/62500)⟩, ⟨149, true, (50553/500000)⟩, ⟨248, true, (112781/1000000)⟩, ⟨158, true, (341517/1000000)⟩, ⟨469, true, (383327/1000000)⟩, ⟨124, true, (707849/1000000)⟩, ⟨157, true, (155517/1000000)⟩, ⟨347, false, (75497/250000)⟩, ⟨158, false, (196235072879/250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5463177659/11000000000)⟩, ⟨349, false, (20550515423/25000000000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨345, false, (25532069711/50000000000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (216853/250000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25743655491/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (101370544741/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 20, 21, 22, 23, 24, 25, 27, 30, 37, 41, 42, 48, 49, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [37, 3, 60, 62, 39, 55, 23], ⟨146, false, (39159/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [36, 55, 58, 19, 20, 27, 4], ⟨679, true, (6011/31250)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [34, 49, 6, 59, 72, 16], ⟨57, true, (90819/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [35, 50, 7, 60, 67, 65, 25], ⟨267, true, (50677/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [3, 24, 11, 56, 31, 4], ⟨247, true, (33117/250000)⟩⟩, ⟨.polynomial 42, [1, 12], ⟨124, true, (17699/25000)⟩⟩, ⟨.polynomial 43, [2, 13], ⟨249, true, (17699/25000)⟩⟩, ⟨.polynomial 45, [76, 8, 63], ⟨13, true, (31681/100000)⟩⟩]
def state36 : List Endpoint := [⟨13, true, (31681/100000)⟩, ⟨249, true, (17699/25000)⟩, ⟨124, true, (17699/25000)⟩, ⟨247, true, (33117/250000)⟩, ⟨267, true, (50677/500000)⟩, ⟨57, true, (90819/500000)⟩, ⟨679, true, (6011/31250)⟩, ⟨146, false, (39159/62500)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 46, [77, 74, 17], ⟨38, true, (347551/1000000)⟩⟩, ⟨.polynomial 47, [6, 30, 56], ⟨58, true, (463221/1000000)⟩⟩, ⟨.polynomial 48, [5, 26, 64], ⟨245, true, (89179/250000)⟩⟩, ⟨.polynomial 49, [73, 71, 14], ⟨259, true, (215047/500000)⟩⟩, ⟨.polynomial 50, [69, 16, 59], ⟨358, true, (347551/1000000)⟩⟩, ⟨.polynomial 51, [20, 62, 11], ⟨469, true, (96277/250000)⟩⟩, ⟨.polynomial 0, [79, 38, 77, 8, 50], ⟨234, true, (29037/250000)⟩⟩, ⟨.polynomial 1, [4, 75, 8, 77, 52], ⟨246, true, (66597/500000)⟩⟩]
def state37 : List Endpoint := [⟨246, true, (66597/500000)⟩, ⟨234, true, (29037/250000)⟩, ⟨469, true, (96277/250000)⟩, ⟨358, true, (347551/1000000)⟩, ⟨259, true, (215047/500000)⟩, ⟨245, true, (89179/250000)⟩, ⟨58, true, (463221/1000000)⟩, ⟨38, true, (347551/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 3, [8, 3, 7, 74, 59], ⟨138, true, (80717/250000)⟩⟩, ⟨.polynomial 6, [2, 68, 11, 76, 51], ⟨248, true, (56403/500000)⟩⟩, ⟨.polynomial 56, [12, 25, 2, 70, 17], ⟨247, true, (132489/1000000)⟩⟩, ⟨.polynomial 7, [89, 66, 9, 76, 51], ⟨57, true, (181649/1000000)⟩⟩, ⟨.polynomial 9, [92, 43, 87, 14, 61], ⟨129, true, (100351/1000000)⟩⟩, ⟨.polynomial 12, [12, 72, 38, 80, 52], ⟨48, true, (11343/62500)⟩⟩, ⟨.polynomial 13, [15, 70, 1, 75, 59], ⟨149, true, (50561/500000)⟩⟩, ⟨.polynomial 16, [17, 89, 74, 94, 5, 24, 59], ⟨46, true, (63587/500000)⟩⟩]
def state38 : List Endpoint := [⟨46, true, (63587/500000)⟩, ⟨149, true, (50561/500000)⟩, ⟨48, true, (11343/62500)⟩, ⟨129, true, (100351/1000000)⟩, ⟨57, true, (181649/1000000)⟩, ⟨247, true, (132489/1000000)⟩, ⟨248, true, (56403/500000)⟩, ⟨138, true, (80717/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 17, [82, 90, 49, 93, 11, 25, 55], ⟨56, true, (177827/1000000)⟩⟩, ⟨.polynomial 54, [50, 89, 8, 87, 12, 86, 36], ⟨268, true, (68861/500000)⟩⟩, ⟨.polynomial 22, [41, 83, 78, 96, 94, 84, 61], ⟨17, true, (263167/1000000)⟩⟩, ⟨.polynomial 23, [95, 14, 77, 97, 5, 84, 62], ⟨78, true, (9433/50000)⟩⟩, ⟨.polynomial 24, [36, 85, 35, 86, 80, 40, 63], ⟨167, true, (201303/1000000)⟩⟩, ⟨.polynomial 57, [6, 93, 8, 39, 22, 85, 68], ⟨369, true, (26737/250000)⟩⟩, ⟨.polynomial 26, [100, 80, 17, 98, 21, 84, 70], ⟨347, true, (65361/500000)⟩⟩, ⟨.polynomial 55, [23, 81, 14, 99, 22, 83, 60], ⟨18, true, (152013/500000)⟩⟩]
def state39 : List Endpoint := [⟨18, true, (152013/500000)⟩, ⟨347, true, (65361/500000)⟩, ⟨369, true, (26737/250000)⟩, ⟨167, true, (201303/1000000)⟩, ⟨78, true, (9433/50000)⟩, ⟨17, true, (263167/1000000)⟩, ⟨268, true, (68861/500000)⟩, ⟨56, true, (177827/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 27, [17, 34, 25, 89, 45, 86, 65], ⟨257, true, (2053/15625)⟩⟩, ⟨.polynomial 60, [22, 38, 86, 94, 21, 41, 71], ⟨156, true, (7627/31250)⟩⟩, ⟨.polynomial 29, [103, 10, 44], ⟨34, true, (80357/200000)⟩⟩, ⟨.polynomial 31, [103, 8, 87], ⟨14, true, (449167/1000000)⟩⟩, ⟨.polynomial 32, [16, 8, 83], ⟨58, true, (463309/1000000)⟩⟩, ⟨.polynomial 33, [101, 97, 7], ⟨239, true, (73237/250000)⟩⟩, ⟨.polynomial 34, [19, 5, 92], ⟨245, true, (356881/1000000)⟩⟩, ⟨.polynomial 61, [101, 100, 5], ⟨125, true, (26879/62500)⟩⟩]
def state40 : List Endpoint := [⟨125, true, (26879/62500)⟩, ⟨245, true, (356881/1000000)⟩, ⟨239, true, (73237/250000)⟩, ⟨58, true, (463309/1000000)⟩, ⟨14, true, (449167/1000000)⟩, ⟨34, true, (80357/200000)⟩, ⟨156, true, (7627/31250)⟩, ⟨257, true, (2053/15625)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨125, true, (26879/62500)⟩, ⟨245, true, (356881/1000000)⟩, ⟨239, true, (73237/250000)⟩, ⟨58, true, (463309/1000000)⟩, ⟨14, true, (449167/1000000)⟩, ⟨34, true, (80357/200000)⟩, ⟨257, true, (2053/15625)⟩, ⟨18, true, (152013/500000)⟩, ⟨347, true, (65361/500000)⟩, ⟨369, true, (26737/250000)⟩, ⟨167, true, (201303/1000000)⟩, ⟨78, true, (9433/50000)⟩, ⟨268, true, (68861/500000)⟩, ⟨56, true, (177827/1000000)⟩, ⟨149, true, (50561/500000)⟩, ⟨57, true, (181649/1000000)⟩, ⟨247, true, (132489/1000000)⟩, ⟨248, true, (56403/500000)⟩, ⟨246, true, (66597/500000)⟩, ⟨234, true, (29037/250000)⟩, ⟨469, true, (96277/250000)⟩, ⟨358, true, (347551/1000000)⟩, ⟨259, true, (215047/500000)⟩, ⟨38, true, (347551/1000000)⟩, ⟨249, true, (17699/25000)⟩, ⟨124, true, (17699/25000)⟩, ⟨267, true, (50677/500000)⟩, ⟨568, true, (180037/500000)⟩, ⟨158, true, (341517/1000000)⟩, ⟨157, true, (155517/1000000)⟩, ⟨347, false, (75497/250000)⟩, ⟨158, false, (196235072879/250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5463177659/11000000000)⟩, ⟨349, false, (20550515423/25000000000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨345, false, (25532069711/50000000000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (216853/250000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25743655491/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (101370544741/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 17, 20, 21, 22, 24, 25, 26, 27, 28, 31, 33, 34, 36, 46, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 36, [62, 26, 10], ⟨127, true, (395657/1000000)⟩⟩, ⟨.polynomial 37, [9, 59, 56], ⟨345, true, (158361/500000)⟩⟩, ⟨.polynomial 58, [29, 35], ⟨356, true, (92631/500000)⟩⟩, ⟨.polynomial 41, [1], ⟨135, false, (341639/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [50, 67, 17, 76, 9, 23, 2], ⟨346, true, (2271/12500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [51, 68, 18, 77, 28, 69, 26], ⟨368, true, (80809/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [51, 18, 73, 78, 10, 31, 58], ⟨146, true, (395719/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [52, 19, 74, 79, 76, 23, 58], ⟨467, true, (12471/125000)⟩⟩]
def state41 : List Endpoint := [⟨467, true, (12471/125000)⟩, ⟨146, true, (395719/1000000)⟩, ⟨368, true, (80809/500000)⟩, ⟨346, true, (2271/12500)⟩, ⟨135, false, (341639/500000)⟩, ⟨356, true, (92631/500000)⟩, ⟨345, true, (158361/500000)⟩, ⟨127, true, (395657/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [51, 63, 23, 77, 31, 68, 29], ⟨378, true, (80809/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [49, 2, 71, 27, 31, 63, 58], ⟨569, true, (24563/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [50, 63, 9, 26, 32, 64, 59], ⟨579, true, (12887/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [50, 31, 72, 29, 84, 15, 79], ⟨16, true, (130813/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [50, 2, 73, 75, 13, 36], ⟨246, true, (26643/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [51, 3, 74, 76, 53, 69, 27], ⟨146, false, (313271/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,1, true⟩, [50, 69, 72, 22, 80, 39, 14], ⟨127, true, (79159/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [51, 70, 73, 23, 24, 35, 5], ⟨679, true, (193109/1000000)⟩⟩]
def state42 : List Endpoint := [⟨679, true, (193109/1000000)⟩, ⟨127, true, (79159/200000)⟩, ⟨146, false, (313271/500000)⟩, ⟨246, true, (26643/200000)⟩, ⟨16, true, (130813/1000000)⟩, ⟨579, true, (12887/100000)⟩, ⟨569, true, (24563/100000)⟩, ⟨378, true, (80809/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [49, 64, 7, 74, 87, 19], ⟨57, true, (90833/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [50, 65, 8, 75, 82, 80, 29], ⟨267, true, (50687/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 28, 10, 71, 43, 5], ⟨247, true, (66253/500000)⟩⟩, ⟨.polynomial 42, [1, 11], ⟨124, true, (88499/125000)⟩⟩, ⟨.polynomial 43, [2, 12], ⟨249, true, (88499/125000)⟩⟩, ⟨.polynomial 45, [91, 9, 78], ⟨13, true, (316813/1000000)⟩⟩, ⟨.polynomial 46, [92, 89, 16], ⟨38, true, (173809/500000)⟩⟩, ⟨.polynomial 47, [6, 34, 71], ⟨58, true, (231663/500000)⟩⟩]
def state43 : List Endpoint := [⟨58, true, (231663/500000)⟩, ⟨38, true, (173809/500000)⟩, ⟨13, true, (316813/1000000)⟩, ⟨249, true, (88499/125000)⟩, ⟨124, true, (88499/125000)⟩, ⟨247, true, (66253/500000)⟩, ⟨267, true, (50687/500000)⟩, ⟨57, true, (90833/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 48, [5, 30, 79], ⟨245, true, (178449/500000)⟩⟩, ⟨.polynomial 49, [88, 86, 15], ⟨259, true, (43163/100000)⟩⟩, ⟨.polynomial 50, [84, 17, 74], ⟨358, true, (173809/500000)⟩⟩, ⟨.polynomial 51, [19, 77, 11], ⟨469, true, (385877/1000000)⟩⟩, ⟨.polynomial 0, [94, 45, 92, 8, 65], ⟨234, true, (363/3125)⟩⟩, ⟨.polynomial 1, [4, 90, 8, 92, 67], ⟨246, true, (133221/1000000)⟩⟩, ⟨.polynomial 3, [8, 3, 7, 89, 74], ⟨138, true, (322931/1000000)⟩⟩, ⟨.polynomial 6, [2, 83, 11, 91, 66], ⟨248, true, (112813/1000000)⟩⟩]
def state44 : List Endpoint := [⟨248, true, (112813/1000000)⟩, ⟨138, true, (322931/1000000)⟩, ⟨246, true, (133221/1000000)⟩, ⟨234, true, (363/3125)⟩, ⟨469, true, (385877/1000000)⟩, ⟨358, true, (173809/500000)⟩, ⟨259, true, (43163/100000)⟩, ⟨245, true, (178449/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨248, true, (112813/1000000)⟩, ⟨138, true, (322931/1000000)⟩, ⟨246, true, (133221/1000000)⟩, ⟨234, true, (363/3125)⟩, ⟨469, true, (385877/1000000)⟩, ⟨358, true, (173809/500000)⟩, ⟨259, true, (43163/100000)⟩, ⟨58, true, (231663/500000)⟩, ⟨38, true, (173809/500000)⟩, ⟨13, true, (316813/1000000)⟩, ⟨249, true, (88499/125000)⟩, ⟨124, true, (88499/125000)⟩, ⟨127, true, (79159/200000)⟩, ⟨146, false, (313271/500000)⟩, ⟨16, true, (130813/1000000)⟩, ⟨579, true, (12887/100000)⟩, ⟨467, true, (12471/125000)⟩, ⟨146, true, (395719/1000000)⟩, ⟨346, true, (2271/12500)⟩, ⟨135, false, (341639/500000)⟩, ⟨356, true, (92631/500000)⟩, ⟨239, true, (73237/250000)⟩, ⟨14, true, (449167/1000000)⟩, ⟨18, true, (152013/500000)⟩, ⟨149, true, (50561/500000)⟩, ⟨158, true, (341517/1000000)⟩, ⟨157, true, (155517/1000000)⟩, ⟨347, false, (75497/250000)⟩, ⟨158, false, (196235072879/250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5463177659/11000000000)⟩, ⟨349, false, (20550515423/25000000000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨345, false, (25532069711/50000000000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (216853/250000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25743655491/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (101370544741/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 17, 18, 20, 21, 24, 25, 27, 28, 29, 34, 36, 39, 46, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 56, [11, 16, 2, 50, 13], ⟨247, true, (4141/31250)⟩⟩, ⟨.polynomial 7, [69, 46, 8, 56, 31], ⟨57, true, (181669/1000000)⟩⟩, ⟨.polynomial 9, [72, 26, 67, 13, 41], ⟨129, true, (100357/1000000)⟩⟩, ⟨.polynomial 12, [11, 52, 26, 60, 32], ⟨48, true, (5673/31250)⟩⟩, ⟨.polynomial 13, [14, 50, 1, 55, 39], ⟨149, true, (101127/1000000)⟩⟩, ⟨.polynomial 16, [16, 69, 54, 74, 5, 19, 39], ⟨46, true, (127179/1000000)⟩⟩, ⟨.polynomial 17, [62, 70, 31, 73, 11, 20, 35], ⟨56, true, (88921/500000)⟩⟩, ⟨.polynomial 54, [32, 69, 8, 67, 12, 66, 26], ⟨268, true, (551/4000)⟩⟩]
def state45 : List Endpoint := [⟨268, true, (551/4000)⟩, ⟨56, true, (88921/500000)⟩, ⟨46, true, (127179/1000000)⟩, ⟨149, true, (101127/1000000)⟩, ⟨48, true, (5673/31250)⟩, ⟨129, true, (100357/1000000)⟩, ⟨57, true, (181669/1000000)⟩, ⟨247, true, (4141/31250)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 22, [30, 63, 58, 76, 74, 64, 41], ⟨17, true, (65793/250000)⟩⟩, ⟨.polynomial 23, [75, 14, 57, 77, 5, 64, 42], ⟨78, true, (188681/1000000)⟩⟩, ⟨.polynomial 24, [27, 65, 26, 66, 60, 30, 43], ⟨167, true, (4027/20000)⟩⟩, ⟨.polynomial 57, [6, 73, 8, 29, 21, 65, 48], ⟨369, true, (106961/1000000)⟩⟩, ⟨.polynomial 26, [80, 60, 17, 78, 20, 64, 50], ⟨347, true, (130737/1000000)⟩⟩, ⟨.polynomial 55, [22, 61, 14, 79, 21, 63, 40], ⟨18, true, (304067/1000000)⟩⟩, ⟨.polynomial 27, [17, 29, 24, 69, 35, 66, 45], ⟨257, true, (32863/250000)⟩⟩, ⟨.polynomial 29, [82, 9, 33], ⟨34, true, (401859/1000000)⟩⟩]
def state46 : List Endpoint := [⟨34, true, (401859/1000000)⟩, ⟨257, true, (32863/250000)⟩, ⟨18, true, (304067/1000000)⟩, ⟨347, true, (130737/1000000)⟩, ⟨369, true, (106961/1000000)⟩, ⟨167, true, (4027/20000)⟩, ⟨78, true, (188681/1000000)⟩, ⟨17, true, (65793/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 31, [82, 7, 66], ⟨14, true, (112293/250000)⟩⟩, ⟨.polynomial 32, [15, 7, 62], ⟨58, true, (9267/20000)⟩⟩, ⟨.polynomial 33, [80, 76, 6], ⟨239, true, (292961/1000000)⟩⟩, ⟨.polynomial 34, [18, 4, 71], ⟨245, true, (89241/250000)⟩⟩, ⟨.polynomial 37, [7, 75, 72], ⟨345, true, (316737/1000000)⟩⟩, ⟨.polynomial 41, [0], ⟨135, false, (683263/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [65, 82, 15, 91, 6, 25, 1], ⟨346, true, (181701/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [66, 83, 16, 92, 31, 84, 28], ⟨368, true, (40409/250000)⟩⟩]
def state47 : List Endpoint := [⟨368, true, (40409/250000)⟩, ⟨346, true, (181701/1000000)⟩, ⟨135, false, (683263/1000000)⟩, ⟨345, true, (316737/1000000)⟩, ⟨245, true, (89241/250000)⟩, ⟨239, true, (292961/1000000)⟩, ⟨58, true, (9267/20000)⟩, ⟨14, true, (112293/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [66, 16, 88, 93, 7, 35, 73], ⟨146, true, (79147/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [67, 17, 89, 94, 91, 24, 73], ⟨467, true, (24943/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [66, 78, 24, 92, 34, 83, 31], ⟨378, true, (40409/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [64, 2, 86, 29, 33, 78, 73], ⟨569, true, (61583/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [65, 78, 40, 27, 34, 79, 74], ⟨579, true, (64517/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [64, 1, 87, 89, 9, 39], ⟨246, true, (133229/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [65, 2, 88, 90, 67, 83, 25], ⟨146, false, (626541/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [64, 83, 86, 18, 19, 35, 3], ⟨679, true, (1209/6250)⟩⟩]
def state48 : List Endpoint := [⟨679, true, (1209/6250)⟩, ⟨146, false, (626541/1000000)⟩, ⟨246, true, (133229/1000000)⟩, ⟨579, true, (64517/500000)⟩, ⟨569, true, (61583/250000)⟩, ⟨378, true, (40409/250000)⟩, ⟨467, true, (24943/250000)⟩, ⟨146, true, (79147/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨679, true, (1209/6250)⟩, ⟨146, false, (626541/1000000)⟩, ⟨246, true, (133229/1000000)⟩, ⟨579, true, (64517/500000)⟩, ⟨569, true, (61583/250000)⟩, ⟨378, true, (40409/250000)⟩, ⟨467, true, (24943/250000)⟩, ⟨368, true, (40409/250000)⟩, ⟨346, true, (181701/1000000)⟩, ⟨135, false, (683263/1000000)⟩, ⟨239, true, (292961/1000000)⟩, ⟨58, true, (9267/20000)⟩, ⟨14, true, (112293/250000)⟩, ⟨257, true, (32863/250000)⟩, ⟨18, true, (304067/1000000)⟩, ⟨167, true, (4027/20000)⟩, ⟨268, true, (551/4000)⟩, ⟨149, true, (101127/1000000)⟩, ⟨248, true, (112813/1000000)⟩, ⟨13, true, (316813/1000000)⟩, ⟨124, true, (88499/125000)⟩, ⟨16, true, (130813/1000000)⟩, ⟨158, true, (341517/1000000)⟩, ⟨157, true, (155517/1000000)⟩, ⟨347, false, (75497/250000)⟩, ⟨158, false, (196235072879/250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5463177659/11000000000)⟩, ⟨349, false, (20550515423/25000000000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨345, false, (25532069711/50000000000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (216853/250000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (101370544741/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 13, 14, 15, 17, 18, 21, 24, 27, 32, 41, 43, 46, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [27, 42, 5, 51, 64, 11], ⟨57, true, (90837/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [28, 43, 6, 52, 59, 57, 17], ⟨267, true, (101379/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [3, 17, 8, 49, 22, 4], ⟨247, true, (66259/500000)⟩⟩, ⟨.polynomial 42, [1, 9], ⟨124, true, (708001/1000000)⟩⟩, ⟨.polynomial 43, [2, 10], ⟨249, true, (708001/1000000)⟩⟩, ⟨.polynomial 46, [68, 65, 12], ⟨38, true, (86909/250000)⟩⟩, ⟨.polynomial 48, [3, 19, 55], ⟨245, true, (35697/100000)⟩⟩, ⟨.polynomial 49, [63, 61, 11], ⟨259, true, (108083/250000)⟩⟩]
def state49 : List Endpoint := [⟨259, true, (108083/250000)⟩, ⟨245, true, (35697/100000)⟩, ⟨38, true, (86909/250000)⟩, ⟨249, true, (708001/1000000)⟩, ⟨124, true, (708001/1000000)⟩, ⟨247, true, (66259/500000)⟩, ⟨267, true, (101379/1000000)⟩, ⟨57, true, (90837/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 50, [59, 13, 50], ⟨358, true, (86909/250000)⟩⟩, ⟨.polynomial 51, [15, 53, 9], ⟨469, true, (96553/250000)⟩⟩, ⟨.polynomial 0, [69, 28, 67, 6, 41], ⟨234, true, (116163/1000000)⟩⟩, ⟨.polynomial 1, [4, 65, 6, 67, 43], ⟨246, true, (133231/1000000)⟩⟩, ⟨.polynomial 3, [31, 3, 6, 64, 50], ⟨138, true, (80737/250000)⟩⟩, ⟨.polynomial 6, [2, 59, 9, 66, 42], ⟨248, true, (22563/200000)⟩⟩, ⟨.polynomial 56, [10, 20, 2, 61, 15], ⟨247, true, (132519/1000000)⟩⟩, ⟨.polynomial 9, [81, 32, 76, 11, 51], ⟨129, true, (100359/1000000)⟩⟩]
def state50 : List Endpoint := [⟨129, true, (100359/1000000)⟩, ⟨247, true, (132519/1000000)⟩, ⟨248, true, (22563/200000)⟩, ⟨138, true, (80737/250000)⟩, ⟨246, true, (133231/1000000)⟩, ⟨234, true, (116163/1000000)⟩, ⟨469, true, (96553/250000)⟩, ⟨358, true, (86909/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 12, [10, 62, 30, 69, 42], ⟨48, true, (45387/250000)⟩⟩, ⟨.polynomial 16, [13, 77, 63, 82, 3, 38, 48], ⟨46, true, (6359/50000)⟩⟩, ⟨.polynomial 17, [70, 78, 40, 81, 9, 39, 44], ⟨56, true, (35569/200000)⟩⟩, ⟨.polynomial 54, [41, 77, 6, 75, 10, 74, 28], ⟨268, true, (68879/500000)⟩⟩, ⟨.polynomial 22, [32, 71, 67, 84, 82, 72, 50], ⟨17, true, (263173/1000000)⟩⟩, ⟨.polynomial 23, [83, 12, 66, 85, 4, 72, 51], ⟨78, true, (188687/1000000)⟩⟩, ⟨.polynomial 26, [86, 67, 13, 84, 16, 71, 57], ⟨347, true, (130741/1000000)⟩⟩, ⟨.polynomial 27, [12, 26, 18, 74, 33, 72, 51], ⟨257, true, (65739/500000)⟩⟩]
def state51 : List Endpoint := [⟨257, true, (65739/500000)⟩, ⟨347, true, (130741/1000000)⟩, ⟨78, true, (188687/1000000)⟩, ⟨17, true, (263173/1000000)⟩, ⟨268, true, (68879/500000)⟩, ⟨56, true, (35569/200000)⟩, ⟨46, true, (6359/50000)⟩, ⟨48, true, (45387/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨257, true, (65739/500000)⟩, ⟨347, true, (130741/1000000)⟩, ⟨78, true, (188687/1000000)⟩, ⟨17, true, (263173/1000000)⟩, ⟨268, true, (68879/500000)⟩, ⟨56, true, (35569/200000)⟩, ⟨46, true, (6359/50000)⟩, ⟨129, true, (100359/1000000)⟩, ⟨247, true, (132519/1000000)⟩, ⟨246, true, (133231/1000000)⟩, ⟨234, true, (116163/1000000)⟩, ⟨469, true, (96553/250000)⟩, ⟨358, true, (86909/250000)⟩, ⟨259, true, (108083/250000)⟩, ⟨38, true, (86909/250000)⟩, ⟨249, true, (708001/1000000)⟩, ⟨124, true, (708001/1000000)⟩, ⟨57, true, (90837/500000)⟩, ⟨146, false, (626541/1000000)⟩, ⟨346, true, (181701/1000000)⟩, ⟨158, true, (341517/1000000)⟩, ⟨157, true, (155517/1000000)⟩, ⟨347, false, (75497/250000)⟩, ⟨158, false, (196235072879/250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5463177659/11000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (216853/250000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (101370544741/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 8, 9, 12, 13, 14, 15, 16, 18, 19, 20, 23, 25, 32, 46, 47, 48, 49, 50, 51, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 29, [55, 6, 19], ⟨34, true, (401881/1000000)⟩⟩, ⟨.polynomial 31, [55, 4, 40], ⟨14, true, (449173/1000000)⟩⟩, ⟨.polynomial 32, [19, 4, 37], ⟨58, true, (463361/1000000)⟩⟩, ⟨.polynomial 34, [11, 3, 44], ⟨245, true, (356997/1000000)⟩⟩, ⟨.polynomial 37, [5, 47, 45], ⟨345, true, (316741/1000000)⟩⟩, ⟨.polynomial 41, [0], ⟨135, false, (683259/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [39, 54, 11, 63, 5, 16, 1], ⟨346, true, (181707/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [40, 55, 12, 64, 21, 56, 19], ⟨368, true, (161641/1000000)⟩⟩]
def state52 : List Endpoint := [⟨368, true, (161641/1000000)⟩, ⟨346, true, (181707/1000000)⟩, ⟨135, false, (683259/1000000)⟩, ⟨345, true, (316741/1000000)⟩, ⟨245, true, (356997/1000000)⟩, ⟨58, true, (463361/1000000)⟩, ⟨14, true, (449173/1000000)⟩, ⟨34, true, (401881/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [40, 12, 60, 65, 6, 24, 46], ⟨146, true, (395739/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [41, 13, 61, 66, 63, 17, 46], ⟨467, true, (99773/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [40, 51, 27, 64, 24, 55, 22], ⟨378, true, (161641/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [39, 2, 58, 20, 24, 51, 47], ⟨569, true, (246651/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [39, 23, 58, 21, 70, 10, 65], ⟨16, true, (65407/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [39, 1, 59, 61, 9, 28], ⟨246, true, (26647/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [39, 49, 3, 57, 70, 11], ⟨57, true, (45419/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [40, 50, 4, 58, 65, 63, 19], ⟨267, true, (101381/1000000)⟩⟩]
def state53 : List Endpoint := [⟨267, true, (101381/1000000)⟩, ⟨57, true, (45419/250000)⟩, ⟨246, true, (26647/200000)⟩, ⟨16, true, (65407/500000)⟩, ⟨569, true, (246651/1000000)⟩, ⟨378, true, (161641/1000000)⟩, ⟨467, true, (99773/1000000)⟩, ⟨146, true, (395739/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 42, [0, 6], ⟨124, true, (177001/250000)⟩⟩, ⟨.polynomial 43, [1, 7], ⟨249, true, (177001/250000)⟩⟩, ⟨.polynomial 45, [73, 5, 60], ⟨13, true, (158407/500000)⟩⟩, ⟨.polynomial 46, [74, 71, 11], ⟨38, true, (347641/1000000)⟩⟩, ⟨.polynomial 49, [68, 66, 8], ⟨259, true, (432651/1000000)⟩⟩, ⟨.polynomial 50, [64, 10, 56], ⟨358, true, (347641/1000000)⟩⟩, ⟨.polynomial 3, [3, 0, 2, 66, 53], ⟨138, true, (322953/1000000)⟩⟩, ⟨.polynomial 56, [6, 13, 9, 62, 41], ⟨247, true, (66261/500000)⟩⟩]
def state54 : List Endpoint := [⟨247, true, (66261/500000)⟩, ⟨138, true, (322953/1000000)⟩, ⟨358, true, (347641/1000000)⟩, ⟨259, true, (432651/1000000)⟩, ⟨38, true, (347641/1000000)⟩, ⟨13, true, (158407/500000)⟩, ⟨249, true, (177001/250000)⟩, ⟨124, true, (177001/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 13, [6, 60, 31, 64, 50], ⟨149, true, (101129/1000000)⟩⟩, ⟨.polynomial 17, [69, 77, 45, 80, 3, 12, 49], ⟨56, true, (88923/500000)⟩⟩, ⟨.polynomial 54, [46, 76, 3, 74, 4, 73, 20], ⟨268, true, (861/6250)⟩⟩, ⟨.polynomial 57, [2, 77, 34, 20, 9, 69, 55], ⟨369, true, (53483/500000)⟩⟩, ⟨.polynomial 26, [84, 65, 6, 82, 8, 69, 57], ⟨347, true, (65371/500000)⟩⟩, ⟨.polynomial 55, [10, 66, 6, 83, 9, 68, 51], ⟨18, true, (304081/1000000)⟩⟩, ⟨.polynomial 33, [80, 76, 2], ⟨239, true, (146483/500000)⟩⟩, ⟨.polynomial 37, [2, 74, 72], ⟨345, true, (158371/500000)⟩⟩]
def state55 : List Endpoint := [⟨345, true, (158371/500000)⟩, ⟨239, true, (146483/500000)⟩, ⟨18, true, (304081/1000000)⟩, ⟨347, true, (65371/500000)⟩, ⟨369, true, (53483/500000)⟩, ⟨268, true, (861/6250)⟩, ⟨56, true, (88923/500000)⟩, ⟨149, true, (101129/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨345, true, (158371/500000)⟩, ⟨239, true, (146483/500000)⟩, ⟨18, true, (304081/1000000)⟩, ⟨268, true, (861/6250)⟩, ⟨56, true, (88923/500000)⟩, ⟨247, true, (66261/500000)⟩, ⟨358, true, (347641/1000000)⟩, ⟨259, true, (432651/1000000)⟩, ⟨38, true, (347641/1000000)⟩, ⟨13, true, (158407/500000)⟩, ⟨124, true, (177001/250000)⟩, ⟨267, true, (101381/1000000)⟩, ⟨57, true, (45419/250000)⟩, ⟨246, true, (26647/200000)⟩, ⟨14, true, (449173/1000000)⟩, ⟨157, true, (155517/1000000)⟩, ⟨158, false, (196235072879/250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨45, false, (69/100)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (101370544741/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 5, 6, 8, 10, 11, 12, 13, 15, 16, 17, 18, 30, 53, 55, 56, 60, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 41, [0], ⟨135, false, (341629/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [22, 36, 5, 45, 9, 37, 7], ⟨368, true, (80821/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [22, 5, 41, 46, 16, 12, 28], ⟨146, true, (19787/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [23, 6, 42, 47, 44, 8, 28], ⟨467, true, (49887/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [23, 33, 16, 45, 12, 36, 10], ⟨378, true, (80821/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [23, 2, 39, 18, 12, 33, 29], ⟨569, true, (61699/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [22, 28, 29, 21, 49, 15, 14], ⟨37, true, (345437/1000000)⟩⟩, ⟨.polynomial 42, [18, 3], ⟨124, true, (141601/200000)⟩⟩]
def state56 : List Endpoint := [⟨124, true, (141601/200000)⟩, ⟨37, true, (345437/1000000)⟩, ⟨569, true, (61699/250000)⟩, ⟨378, true, (80821/500000)⟩, ⟨467, true, (49887/500000)⟩, ⟨146, true, (19787/50000)⟩, ⟨368, true, (80821/500000)⟩, ⟨135, false, (341629/500000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 43, [19, 4], ⟨249, true, (141601/200000)⟩⟩, ⟨.polynomial 46, [51, 48, 7], ⟨38, true, (173821/500000)⟩⟩, ⟨.polynomial 49, [45, 43, 4], ⟨259, true, (108199/250000)⟩⟩, ⟨.polynomial 50, [42, 6, 34], ⟨358, true, (173821/500000)⟩⟩, ⟨.polynomial 12, [2, 38, 14, 44, 29], ⟨48, true, (181553/1000000)⟩⟩]
def state57 : List Endpoint := [⟨48, true, (181553/1000000)⟩, ⟨358, true, (173821/500000)⟩, ⟨259, true, (108199/250000)⟩, ⟨38, true, (173821/500000)⟩, ⟨249, true, (141601/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-173821/500000),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-449173/1000000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-141601/200000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-108199/250000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-173821/500000),[])]
def factor7 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((341629/500000),[])]
def factor8 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-279/1000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-345437/1000000),[])]
def factor18 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5]),(-1,[3])]
def factor20 : Polynomial := [(1,[2]),(-1,[4])]
def factor21 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[6]), (-1,[1])]
def factor27 : Polynomial := [(-1,[7]), (1,[0])]
def factor28 : Polynomial := [(1,[4]),(-1,[3])]
def factor29 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation30
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation30
def factor30 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (0,2,4,7) [6] false
end CoordinateRelation31
def factor31 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[9]), (-1,[3, 8]), (1,[0, 8]), ((-449/1000),[])]
def factor32 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-181553/1000000),[])]
def factor34 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-146483/500000),[])]
def factor36 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-141601/200000),[])]
def factor37 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-49887/500000),[])]
def factor38 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state57, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (173821/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((173821/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (449173/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((449173/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (141601/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((141601/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (108199/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((108199/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (173821/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((173821/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (341629/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((341629/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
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
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (345437/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((345437/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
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
  · have he := p.projected_budgets.2.t6
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order.1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.order.2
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
  · have hr := quad_cost_clause p.domain hs (0,2,4,7) [6] false (by decide +kernel)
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
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (181553/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((181553/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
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
  · have he := hb (⟨239, true, (146483/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((146483/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (141601/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((141601/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (49887/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((49887/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((37571/200000),(200427/500000)), ((5527/40000),(440529/1000000)), ((284997/500000),(369053/500000)), ((553717/1000000),(369053/500000)), ((284997/500000),(369053/500000)), ((84111/125000),(169047/200000)), ((115099/500000),(225709/500000)), ((37571/200000),(346207/1000000)), ((330313/500000),(397239/500000)), ((32327/62500),(691907/1000000)), ((114293/125000),1), ((150049/500000),(120487/250000)), ((5527/40000),(319807/1000000)), ((429529/500000),1)]

def box0 : Box := [((125103/1000000),(106431/250000)), ((31007/250000),(274259/500000)), ((265469/500000),(858349/1000000)), ((212331/500000),(216853/250000)), ((69603/125000),(216853/250000)), ((143569/250000),(874897/1000000)), ((54257/250000),(299849/500000)), ((125103/1000000),(453337/1000000)), ((105021/250000),(220/251)), ((88399/250000),(389399/500000)), ((727931/1000000),1), ((210869/1000000),(31657/55000)), ((31007/250000),(54327/125000)), ((376313/500000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(210869/1000000)⟩, ⟨1,0,false,(106431/250000)⟩, ⟨1,5,true,(143569/250000)⟩, ⟨2,1,false,(274259/500000)⟩, ⟨3,13,true,(376313/500000)⟩, ⟨4,4,true,(69603/125000)⟩, ⟨4,12,false,(54327/125000)⟩, ⟨5,2,false,(858349/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpppmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((125103/1000000),(106431/250000)), ((31007/250000),(274259/500000)), ((265469/500000),(781919/1000000)), ((439363/1000000),(216853/250000)), ((69603/125000),(796177/1000000)), ((143569/250000),(430819/500000)), ((54257/250000),(299849/500000)), ((1767/12500),(453337/1000000)), ((105021/250000),(220/251)), ((88399/250000),(389399/500000)), ((442019/500000),1), ((210869/1000000),(31657/55000)), ((31007/250000),(54327/125000)), ((757403/1000000),1)]
def cutGroup1 : List Cut := [⟨5,10,true,(752183/1000000)⟩, ⟨6,2,false,(781919/1000000)⟩, ⟨6,10,true,(442019/500000)⟩, ⟨7,4,false,(796177/1000000)⟩, ⟨8,3,true,(439363/1000000)⟩, ⟨9,5,false,(430819/500000)⟩, ⟨9,13,true,(757403/1000000)⟩, ⟨10,7,true,(1767/12500)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((125103/1000000),(106431/250000)), ((31007/250000),(274259/500000)), ((265469/500000),(781919/1000000)), ((439363/1000000),(216853/250000)), ((69603/125000),(796177/1000000)), ((143569/250000),(430819/500000)), ((54257/250000),(68213/125000)), ((156731/1000000),(414503/1000000)), ((633091/1000000),(858349/1000000)), ((208529/500000),(154719/200000)), ((442019/500000),1), ((210869/1000000),(31657/55000)), ((31007/250000),(54327/125000)), ((757403/1000000),1)]
def cutGroup2 : List Cut := [⟨11,6,false,(68213/125000)⟩, ⟨12,8,false,(858349/1000000)⟩, ⟨13,9,false,(154719/200000)⟩, ⟨14,7,true,(156731/1000000)⟩, ⟨15,7,false,(414503/1000000)⟩, ⟨16,8,true,(633091/1000000)⟩, ⟨17,9,true,(388087/1000000)⟩, ⟨18,9,true,(208529/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((1767/12500),(106431/250000)), ((16207/125000),(274259/500000)), ((69603/125000),(781919/1000000)), ((439363/1000000),(10733/12500)), ((69603/125000),(781919/1000000)), ((143569/250000),(10733/12500)), ((54257/250000),(68213/125000)), ((156731/1000000),(414503/1000000)), ((633091/1000000),(858349/1000000)), ((208529/500000),(154719/200000)), ((442019/500000),1), ((210869/1000000),(31657/55000)), ((16207/125000),(54327/125000)), ((757403/1000000),1)]
def cutGroup3 : List Cut := [⟨19,3,false,(430819/500000)⟩, ⟨20,2,true,(69603/125000)⟩, ⟨20,4,false,(781919/1000000)⟩, ⟨21,0,true,(1767/12500)⟩, ⟨22,3,false,(10733/12500)⟩, ⟨23,5,false,(10733/12500)⟩, ⟨24,12,true,(16207/125000)⟩, ⟨25,1,true,(16207/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((156731/1000000),(106431/250000)), ((26499/200000),(65531/125000)), ((69603/125000),(781919/1000000)), ((439363/1000000),(781919/1000000)), ((69603/125000),(781919/1000000)), ((600217/1000000),(10733/12500)), ((54257/250000),(68213/125000)), ((156731/1000000),(414503/1000000)), ((633091/1000000),(858349/1000000)), ((112621/250000),(154719/200000)), ((442019/500000),1), ((35687/125000),(31657/55000)), ((16207/125000),(54327/125000)), ((757403/1000000),1)]
def cutGroup4 : List Cut := [⟨26,1,false,(68213/125000)⟩, ⟨27,0,true,(156731/1000000)⟩, ⟨28,3,false,(781919/1000000)⟩, ⟨29,1,false,(65531/125000)⟩, ⟨30,5,true,(600217/1000000)⟩, ⟨31,9,true,(112621/250000)⟩, ⟨32,1,true,(26499/200000)⟩, ⟨0,11,true,(35687/125000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((156731/1000000),(409467/1000000)), ((26499/200000),(456987/1000000)), ((69603/125000),(781919/1000000)), ((467049/1000000),(781919/1000000)), ((69603/125000),(781919/1000000)), ((3229/5000),(10733/12500)), ((54257/250000),(68213/125000)), ((156731/1000000),(414503/1000000)), ((633091/1000000),(858349/1000000)), ((112621/250000),(154719/200000)), ((442019/500000),1), ((35687/125000),(31657/55000)), ((26499/200000),(54327/125000)), ((816139/1000000),1)]
def cutGroup5 : List Cut := [⟨33,3,true,(467049/1000000)⟩, ⟨1,0,false,(409467/1000000)⟩, ⟨1,5,true,(37869/62500)⟩, ⟨34,12,true,(26499/200000)⟩, ⟨35,1,false,(488953/1000000)⟩, ⟨2,1,false,(456987/1000000)⟩, ⟨3,13,true,(816139/1000000)⟩, ⟨36,5,true,(3229/5000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((156731/1000000),(409467/1000000)), ((26499/200000),(456987/1000000)), ((69603/125000),(768753/1000000)), ((534293/1000000),(781919/1000000)), ((565291/1000000),(752603/1000000)), ((3229/5000),(10733/12500)), ((54257/250000),(68213/125000)), ((156731/1000000),(414503/1000000)), ((633091/1000000),(858349/1000000)), ((112621/250000),(154719/200000)), ((906883/1000000),1), ((35687/125000),(572071/1000000)), ((26499/200000),(349123/1000000)), ((816139/1000000),1)]
def cutGroup6 : List Cut := [⟨4,4,true,(565291/1000000)⟩, ⟨4,12,false,(349123/1000000)⟩, ⟨5,3,true,(30959/62500)⟩, ⟨5,11,false,(572071/1000000)⟩, ⟨6,2,false,(768753/1000000)⟩, ⟨6,10,true,(906883/1000000)⟩, ⟨7,4,false,(752603/1000000)⟩, ⟨8,3,true,(534293/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((156731/1000000),(409467/1000000)), ((26499/200000),(456987/1000000)), ((69603/125000),(768753/1000000)), ((534293/1000000),(781919/1000000)), ((565291/1000000),(752603/1000000)), ((3229/5000),(850027/1000000)), ((54257/250000),(647/1250)), ((172179/1000000),(414503/1000000)), ((633091/1000000),(40633/50000)), ((453951/1000000),(713909/1000000)), ((906883/1000000),1), ((35687/125000),(31879/62500)), ((26499/200000),(349123/1000000)), ((831727/1000000),1)]
def cutGroup7 : List Cut := [⟨8,11,false,(31879/62500)⟩, ⟨9,5,false,(850027/1000000)⟩, ⟨9,13,true,(831727/1000000)⟩, ⟨11,6,false,(647/1250)⟩, ⟨12,8,false,(40633/50000)⟩, ⟨37,9,true,(453951/1000000)⟩, ⟨13,9,false,(713909/1000000)⟩, ⟨14,7,true,(172179/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((156731/1000000),(409467/1000000)), ((134141/1000000),(456987/1000000)), ((565291/1000000),(768753/1000000)), ((534293/1000000),(781919/1000000)), ((565291/1000000),(752603/1000000)), ((3229/5000),(850027/1000000)), ((45099/200000),(472933/1000000)), ((172179/1000000),(368537/1000000)), ((653667/1000000),(40633/50000)), ((49653/100000),(713909/1000000)), ((906883/1000000),1), ((35687/125000),(31879/62500)), ((134141/1000000),(349123/1000000)), ((831727/1000000),1)]
def cutGroup8 : List Cut := [⟨15,7,false,(368537/1000000)⟩, ⟨38,6,true,(45099/200000)⟩, ⟨16,8,true,(653667/1000000)⟩, ⟨18,9,true,(49653/100000)⟩, ⟨39,6,false,(472933/1000000)⟩, ⟨20,2,true,(565291/1000000)⟩, ⟨24,12,true,(134141/1000000)⟩, ⟨25,1,true,(134141/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((172179/1000000),(200427/500000)), ((68599/500000),(440529/1000000)), ((565291/1000000),(768753/1000000)), ((534293/1000000),(752603/1000000)), ((565291/1000000),(752603/1000000)), ((84111/125000),(850027/1000000)), ((45099/200000),(472933/1000000)), ((172179/1000000),(368537/1000000)), ((653667/1000000),(40633/50000)), ((49653/100000),(713909/1000000)), ((906883/1000000),1), ((150049/500000),(31879/62500)), ((68599/500000),(349123/1000000)), ((831727/1000000),1)]
def cutGroup9 : List Cut := [⟨27,0,true,(172179/1000000)⟩, ⟨28,3,false,(752603/1000000)⟩, ⟨32,1,true,(68599/500000)⟩, ⟨0,11,true,(150049/500000)⟩, ⟨1,0,false,(200427/500000)⟩, ⟨34,12,true,(68599/500000)⟩, ⟨2,1,false,(440529/1000000)⟩, ⟨36,5,true,(84111/125000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((172179/1000000),(200427/500000)), ((68599/500000),(440529/1000000)), ((565291/1000000),(369053/500000)), ((553717/1000000),(752603/1000000)), ((284997/500000),(370303/500000)), ((84111/125000),(211469/250000)), ((45099/200000),(472933/1000000)), ((172179/1000000),(368537/1000000)), ((653667/1000000),(40633/50000)), ((49653/100000),(713909/1000000)), ((114293/125000),1), ((150049/500000),(120487/250000)), ((68599/500000),(319807/1000000)), ((831727/1000000),1)]
def cutGroup10 : List Cut := [⟨4,4,true,(284997/500000)⟩, ⟨4,12,false,(319807/1000000)⟩, ⟨6,2,false,(369053/500000)⟩, ⟨6,10,true,(114293/125000)⟩, ⟨7,4,false,(370303/500000)⟩, ⟨8,3,true,(553717/1000000)⟩, ⟨8,11,false,(120487/250000)⟩, ⟨9,5,false,(211469/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((172179/1000000),(200427/500000)), ((68599/500000),(440529/1000000)), ((565291/1000000),(369053/500000)), ((553717/1000000),(752603/1000000)), ((284997/500000),(370303/500000)), ((84111/125000),(211469/250000)), ((115099/500000),(472933/1000000)), ((37571/200000),(346207/1000000)), ((330313/500000),(397239/500000)), ((32327/62500),(691907/1000000)), ((114293/125000),1), ((150049/500000),(120487/250000)), ((68599/500000),(319807/1000000)), ((429529/500000),1)]
def cutGroup11 : List Cut := [⟨9,13,true,(429529/500000)⟩, ⟨12,8,false,(397239/500000)⟩, ⟨13,9,false,(691907/1000000)⟩, ⟨14,7,true,(37571/200000)⟩, ⟨15,7,false,(346207/1000000)⟩, ⟨38,6,true,(115099/500000)⟩, ⟨16,8,true,(330313/500000)⟩, ⟨18,9,true,(32327/62500)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨39,6,false,(225709/500000)⟩, ⟨20,2,true,(284997/500000)⟩, ⟨20,4,false,(369053/500000)⟩, ⟨23,5,false,(169047/200000)⟩, ⟨24,12,true,(5527/40000)⟩, ⟨25,1,true,(5527/40000)⟩, ⟨27,0,true,(37571/200000)⟩, ⟨28,3,false,(369053/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRpppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state57, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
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
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  exact coordinate_bounds p hbox hs hstate57


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,5,6) true, Bracket.fact (0,4,7) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,7,9) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,6) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-38980601371/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    apply Bracket.fact_intro (0,4,6) false
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 6 true
            [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((18532824831/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,6) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-10386751013/100000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-419821271/10000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-209620688933/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 true
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((-14201390661/1000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-46994540733/125000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((5159609869/1000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-18621816857/250000000000))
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
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-25151737013/100000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-7411/62500))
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
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((381080793/8000000000))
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
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((-8679851773/62500000000))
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
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-136442532761/500000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-77162856473/250000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((14085325937/250000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-26374246251/100000000000))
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
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-32603674011/250000000000))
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
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-222968740539/1000000000000))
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

def seeds : List Endpoint := [⟨189, false, (44633285153/100000000000)⟩, ⟨158, false, (30113526787/50000000000)⟩, ⟨459, false, (304650870621/1000000000000)⟩, ⟨138, false, (319081794861/500000000000)⟩, ⟨358, false, (215003/500000)⟩, ⟨135, false, (369053/500000)⟩, ⟨134, false, (392086056387/500000000000)⟩, ⟨345, false, (215003/500000)⟩, ⟨128, false, (31801512751/40000000000)⟩, ⟨259, false, (599931/1000000)⟩, ⟨125, false, (138410299119/200000000000)⟩, ⟨249, false, (34473/40000)⟩, ⟨124, false, (33217298017/40000000000)⟩, ⟨16, false, (7418829121/25000000000)⟩, ⟨58, false, (374083581729/500000000000)⟩, ⟨15, false, (12130403057/25000000000)⟩, ⟨14, false, (32869/50000)⟩, ⟨45, false, (150901463793/250000000000)⟩, ⟨38, false, (115177491991/250000000000)⟩, ⟨13, false, (12130403057/25000000000)⟩, ⟨35, false, (369053/500000)⟩, ⟨34, false, (81222715589/125000000000)⟩, ⟨28, false, (218289129363/500000000000)⟩, ⟨12, false, (14479747701/50000000000)⟩, ⟨25, false, (279906965379/500000000000)⟩, ⟨24, false, (137355821577/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (115678981459/1000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (94818911461/500000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (107913943613/500000000000)⟩, ⟨368, true, (50136144849/500000000000)⟩, ⟨138, true, (85023142433/250000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (284997/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (292463584937/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (2374006783/20000000000)⟩, ⟨258, true, (82599590001/250000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (169913815419/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (196510824659/500000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (15545790981/62500000000)⟩, ⟨58, true, (24398479113/50000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (158280766113/500000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (284997/500000)⟩, ⟨34, true, (99098536207/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (44633285153/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((44633285153/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (30113526787/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((30113526787/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (304650870621/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((304650870621/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (319081794861/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((319081794861/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (215003/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((215003/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (369053/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((369053/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (392086056387/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((392086056387/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (215003/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((215003/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (31801512751/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((31801512751/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (599931/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((599931/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (138410299119/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((138410299119/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (34473/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((34473/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (33217298017/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((33217298017/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (7418829121/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((7418829121/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (374083581729/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((374083581729/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (12130403057/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((12130403057/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (32869/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((32869/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (150901463793/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((150901463793/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (115177491991/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((115177491991/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (12130403057/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((12130403057/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (369053/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((369053/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (81222715589/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((81222715589/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (218289129363/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((218289129363/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (14479747701/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((14479747701/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (279906965379/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((279906965379/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (137355821577/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((137355821577/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,9) false (115678981459/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 9 true
              [(1,[6, 13]), (-1,[6]), (-1,[4, 13]), (-1,[7, 12]), (1,[4, 7]), (1,[12])] ((-115678981459/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (94818911461/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-94818911461/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (107913943613/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-107913943613/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,6,8) false (50136144849/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 8 true
              [(1,[6, 11]), (-1,[2, 11]), (-1,[7, 10]), (1,[2, 7])] ((-50136144849/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,1,8) false (85023142433/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 true
              [(-1,[2, 11]), (-1,[5, 10]), (1,[2, 5])] ((-85023142433/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (284997/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-284997/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (292463584937/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-292463584937/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (2374006783/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-2374006783/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,5,8) false (82599590001/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 true
              [(1,[4, 11]), (-1,[1, 11]), (-1,[10]), (1,[1])] ((-82599590001/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (169913815419/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-169913815419/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (196510824659/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-196510824659/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,8) false (15545790981/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 true
              [(-1,[5, 10]), (1,[0, 10])] ((-15545790981/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,5,8) false (24398479113/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-24398479113/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (158280766113/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-158280766113/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (284997/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-284997/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (99098536207/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-99098536207/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,1,6,8⟩
def clause : Clause := [[(-1,[13, 68]), (-1,[36, 18]), (1,[38, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(-1,[36, 89]), (1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(-1,[245, 269]), (1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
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
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [[(-1,[34, 478]), (-1,[47, 348]), (1,[48, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(-1,[35, 578]), (1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,3,4,6,7⟩
def clause : Clause := [[(1,[345, 567]), (-1,[356, 457]), (-1,[357, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(-1,[135, 578]), (-1,[357, 158]), (1,[358, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨1,3,5,8,9⟩
def clause : Clause := [[(1,[135, 189]), (-1,[138, 159]), (-1,[139, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(-1,[256, 89]), (1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 4 0 6 8 9
def clause : Clause := [[(-1,[68, 249]), (1,[689, 24]), (-1,[89, 246]), (-1,[69, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (1,[17, 345]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 5 0 4 7 8
def clause : Clause := [[(-1,[47, 358]), (-1,[478, 35]), (1,[78, 345]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 8 0 4 1 7
def clause : Clause := [[(1,[14, 378]), (-1,[147, 38]), (-1,[17, 348]), (-1,[47, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 8 0 3 1 6
def clause : Clause := [[(1,[13, 468]), (-1,[136, 48]), (-1,[16, 348]), (-1,[36, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [[(-1,[357]), (-1,[378]), (1,[358]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [[(1,[456]), (-1,[467]), (-1,[457]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨1,4,5,6,9⟩
def clause : Clause := [[(-1,[145, 169]), (-1,[146, 159]), (1,[149, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨6,0,3,4,1⟩
def clause : Clause := [[(-1,[36, 146]), (-1,[46, 136]), (1,[16, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(1,[246, 167]), (-1,[126, 467]), (-1,[267, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(-1,[246, 169]), (1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(1,[247, 167]), (-1,[127, 467]), (-1,[267, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨7,4,5,1,6⟩
def clause : Clause := [[(1,[457, 167]), (-1,[147, 567]), (-1,[467, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 0 8 2 3 5 6
def clause : Clause := [[(-1,[235, 68]), (1,[356, 28]), (-1,[256, 38]), (-1,[236, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 0 8 2 3 6 7
def clause : Clause := [[(-1,[236, 78]), (1,[367, 28]), (-1,[267, 38]), (-1,[237, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 0 8 2 4 1 9
def clause : Clause := [[(1,[124, 89]), (-1,[149, 28]), (-1,[129, 48]), (-1,[249, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 0 8 2 5 1 6
def clause : Clause := [[(-1,[125, 68]), (1,[156, 28]), (-1,[126, 58]), (-1,[256, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 0 8 2 6 7 9
def clause : Clause := [[(-1,[267, 89]), (1,[679, 28]), (-1,[279, 68]), (-1,[269, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 2 6 3 5 1 8
def clause : Clause := [[(1,[135, 268]), (-1,[158, 236]), (-1,[138, 256]), (-1,[358, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 2 7 3 1 6 9
def clause : Clause := [[(-1,[136, 279]), (-1,[169, 237]), (1,[369, 127]), (-1,[139, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(-1,[146, 357]), (1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 3 8 4 1 6 7
def clause : Clause := [[(1,[146, 378]), (-1,[167, 348]), (-1,[467, 138]), (-1,[147, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 4 7 0 3 1 8
def clause : Clause := [[(-1,[13, 478]), (-1,[138, 47]), (1,[18, 347]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 4 7 5 1 6 9
def clause : Clause := [[(1,[156, 479]), (-1,[169, 457]), (-1,[569, 147]), (-1,[159, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 1 7 0 3 5 8
def clause : Clause := [[(-1,[35, 178]), (-1,[358, 17]), (1,[58, 137]), (-1,[38, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 1 7 2 3 4 8
def clause : Clause := [[(-1,[234, 178]), (-1,[348, 127]), (1,[248, 137]), (-1,[238, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (0,2,1,7)
def clause : Clause := [[(1,[12]), (-1,[17]), (-1,[27]), (1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.supportPent (1,7,8,6,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C102

namespace C103
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨0,3,6,7,8⟩
def clause : Clause := [[(-1,[36, 78]), (-1,[37, 68]), (1,[38, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨2,3,6,7,9⟩
def clause : Clause := [[(1,[236, 279]), (-1,[237, 269]), (-1,[239, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨2,1,6,7,9⟩
def clause : Clause := [[(1,[126, 279]), (-1,[127, 269]), (-1,[129, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨1,0,2,7,9⟩
def clause : Clause := [[(-1,[12, 179]), (1,[17, 129]), (-1,[19, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨6,0,2,1,7⟩
def clause : Clause := [[(1,[26, 167]), (-1,[16, 267]), (-1,[67, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨6,0,2,1,9⟩
def clause : Clause := [[(-1,[26, 169]), (-1,[16, 269]), (1,[69, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨6,0,2,7,9⟩
def clause : Clause := [[(1,[26, 679]), (-1,[67, 269]), (-1,[69, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨6,2,3,1,9⟩
def clause : Clause := [[(-1,[236, 169]), (1,[126, 369]), (-1,[269, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨6,2,3,7,9⟩
def clause : Clause := [[(1,[236, 679]), (-1,[267, 369]), (-1,[269, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨6,2,1,7,9⟩
def clause : Clause := [[(1,[126, 679]), (-1,[267, 169]), (-1,[269, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [[(-1,[126, 47]), (1,[167, 24]), (-1,[267, 14]), (-1,[127, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 0 1 2 4 5 9
def clause : Clause := [[(-1,[245, 19]), (1,[459, 12]), (-1,[259, 14]), (1,[249, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 0 8 2 1 6 7
def clause : Clause := [[(-1,[126, 78]), (1,[167, 28]), (-1,[267, 18]), (-1,[127, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 0 8 2 1 7 9
def clause : Clause := [[(1,[127, 89]), (-1,[179, 28]), (-1,[279, 18]), (-1,[129, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 0 8 1 6 7 9
def clause : Clause := [[(1,[167, 89]), (-1,[679, 18]), (-1,[179, 68]), (-1,[169, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 2 4 0 3 6 8
def clause : Clause := [[(-1,[36, 248]), (1,[368, 24]), (-1,[68, 234]), (-1,[38, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 2 6 0 5 1 9
def clause : Clause := [[(-1,[15, 269]), (-1,[159, 26]), (-1,[19, 256]), (1,[59, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 2 6 4 5 8 9
def clause : Clause := [[(-1,[458, 269]), (1,[589, 246]), (-1,[489, 256]), (-1,[459, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 3 6 0 5 1 8
def clause : Clause := [[(-1,[15, 368]), (-1,[158, 36]), (1,[18, 356]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 3 6 0 5 1 9
def clause : Clause := [[(1,[15, 369]), (-1,[159, 36]), (-1,[19, 356]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 3 6 0 5 8 9
def clause : Clause := [[(-1,[58, 369]), (-1,[589, 36]), (1,[89, 356]), (-1,[59, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C56.terms (by
      have h := p.upper_area.2
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C57.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C58.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 9) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,7,8,6,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [66, 60, 41], ⟨38, true, (4473/15625)⟩⟩, ⟨.polynomial 1, [53, 50, 30], ⟨259, true, (150839/500000)⟩⟩, ⟨.polynomial 2, [9, 47, 40], ⟨347, false, (122003/500000)⟩⟩, ⟨.polynomial 3, [34, 31, 29], ⟨158, true, (375637/1000000)⟩⟩, ⟨.polynomial 4, [72, 64, 70, 67, 22], ⟨56, true, (213563/1000000)⟩⟩, ⟨.polynomial 5, [72, 65, 71, 67, 23], ⟨16, true, (106529/1000000)⟩⟩, ⟨.polynomial 6, [72, 65, 71, 66, 24], ⟨69, true, (71619/500000)⟩⟩, ⟨.polynomial 7, [62, 56, 60, 59, 16], ⟨246, true, (160261/1000000)⟩⟩]
def state0 : List Endpoint := [⟨246, true, (160261/1000000)⟩, ⟨69, true, (71619/500000)⟩, ⟨16, true, (106529/1000000)⟩, ⟨56, true, (213563/1000000)⟩, ⟨158, true, (375637/1000000)⟩, ⟨347, false, (122003/500000)⟩, ⟨259, true, (150839/500000)⟩, ⟨38, true, (4473/15625)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [62, 57, 0, 58, 19], ⟨126, true, (48481/500000)⟩⟩, ⟨.polynomial 9, [78, 52, 75, 57, 28], ⟨346, true, (188087/1000000)⟩⟩, ⟨.polynomial 10, [78, 53, 76, 56, 29], ⟨356, true, (109249/500000)⟩⟩, ⟨.polynomial 11, [69, 58, 67, 59, 14], ⟨234, true, (1259/10000)⟩⟩, ⟨.polynomial 12, [70, 56, 68, 58, 15], ⟨235, true, (102521/500000)⟩⟩, ⟨.polynomial 13, [85, 48, 77, 67, 29], ⟨247, true, (2753/20000)⟩⟩, ⟨.polynomial 14, [83, 49, 78, 62, 11], ⟨14, true, (374019/1000000)⟩⟩, ⟨.polynomial 15, [84, 47, 79, 62, 12], ⟨48, true, (93263/500000)⟩⟩]
def state1 : List Endpoint := [⟨48, true, (93263/500000)⟩, ⟨14, true, (374019/1000000)⟩, ⟨247, true, (2753/20000)⟩, ⟨235, true, (102521/500000)⟩, ⟨234, true, (1259/10000)⟩, ⟨356, true, (109249/500000)⟩, ⟨346, true, (188087/1000000)⟩, ⟨126, true, (48481/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [4, 50, 70, 63, 22], ⟨248, true, (127099/1000000)⟩⟩, ⟨.polynomial 17, [85, 45, 80, 62, 21], ⟨57, true, (57203/250000)⟩⟩, ⟨.polynomial 18, [7, 56, 63, 57, 25], ⟨567, true, (26899/250000)⟩⟩, ⟨.polynomial 19, [65, 47, 64, 15, 23], ⟨157, true, (204517/1000000)⟩⟩, ⟨.polynomial 20, [87, 50, 81, 66, 35], ⟨139, true, (40681/250000)⟩⟩, ⟨.polynomial 21, [75, 51, 71, 61, 31], ⟨149, true, (3257/25000)⟩⟩, ⟨.polynomial 22, [64, 52, 1, 18, 27], ⟨189, true, (3927/31250)⟩⟩, ⟨.polynomial 23, [71, 83, 57, 89, 70, 17, 26], ⟨46, true, (5657/40000)⟩⟩]
def state2 : List Endpoint := [⟨46, true, (5657/40000)⟩, ⟨189, true, (3927/31250)⟩, ⟨149, true, (3257/25000)⟩, ⟨139, true, (40681/250000)⟩, ⟨157, true, (204517/1000000)⟩, ⟨567, true, (26899/250000)⟩, ⟨57, true, (57203/250000)⟩, ⟨248, true, (127099/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [76, 83, 73, 87, 22, 84, 46], ⟨569, true, (62983/250000)⟩⟩, ⟨.polynomial 25, [85, 78, 84, 17, 18, 8, 50], ⟨689, true, (8289/31250)⟩⟩, ⟨.polynomial 26, [69, 79, 53, 14, 5, 18, 38], ⟨369, true, (123223/1000000)⟩⟩, ⟨.polynomial 27, [93, 78, 87, 14, 26, 79, 51], ⟨368, true, (34127/250000)⟩⟩, ⟨.polynomial 28, [72, 98, 91, 85, 27, 80, 48], ⟨268, true, (66353/500000)⟩⟩, ⟨.polynomial 29, [14, 74, 64, 97, 93, 75, 36], ⟨17, true, (327443/1000000)⟩⟩, ⟨.polynomial 30, [94, 74, 62, 98, 14, 75, 37], ⟨78, true, (111979/500000)⟩⟩, ⟨.polynomial 31, [66, 30, 1, 78, 95, 73, 47], ⟨378, true, (26987/200000)⟩⟩]
def state3 : List Endpoint := [⟨378, true, (26987/200000)⟩, ⟨78, true, (111979/500000)⟩, ⟨17, true, (327443/1000000)⟩, ⟨268, true, (66353/500000)⟩, ⟨368, true, (34127/250000)⟩, ⟨369, true, (123223/1000000)⟩, ⟨689, true, (8289/31250)⟩, ⟨569, true, (62983/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [100, 64, 76, 96, 31, 70, 46], ⟨347, true, (141117/1000000)⟩⟩, ⟨.polynomial 33, [76, 17, 27, 80, 99, 67, 52], ⟨468, true, (27411/250000)⟩⟩, ⟨.polynomial 34, [22, 14, 88, 79, 92, 72, 40], ⟨257, true, (148229/1000000)⟩⟩, ⟨.polynomial 35, [89, 95, 20, 6, 106, 1, 60], ⟨168, true, (22637/100000)⟩⟩, ⟨.polynomial 36, [24, 62, 90, 4, 94, 68, 42], ⟨278, true, (83719/500000)⟩⟩, ⟨.polynomial 37, [107, 97, 8], ⟨28, true, (159353/500000)⟩⟩, ⟨.polynomial 38, [104, 14, 28], ⟨34, true, (26407/62500)⟩⟩, ⟨.polynomial 39, [105, 33, 82], ⟨13, true, (292529/1000000)⟩⟩]
def state4 : List Endpoint := [⟨13, true, (292529/1000000)⟩, ⟨34, true, (26407/62500)⟩, ⟨28, true, (159353/500000)⟩, ⟨278, true, (83719/500000)⟩, ⟨168, true, (22637/100000)⟩, ⟨257, true, (148229/1000000)⟩, ⟨468, true, (27411/250000)⟩, ⟨347, true, (141117/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [106, 100, 12], ⟨38, true, (80627/250000)⟩⟩, ⟨.polynomial 41, [105, 11, 76], ⟨14, true, (513443/1000000)⟩⟩, ⟨.polynomial 42, [24, 11, 70], ⟨58, true, (54577/100000)⟩⟩, ⟨.polynomial 43, [100, 34, 86], ⟨123, true, (141481/500000)⟩⟩, ⟨.polynomial 44, [101, 93, 17], ⟨239, true, (309223/1000000)⟩⟩, ⟨.polynomial 45, [31, 10, 83], ⟨245, true, (378879/1000000)⟩⟩, ⟨.polynomial 46, [98, 95, 21], ⟨259, true, (109483/250000)⟩⟩, ⟨.polynomial 47, [12, 10, 75], ⟨258, true, (408667/1000000)⟩⟩]
def state5 : List Endpoint := [⟨258, true, (408667/1000000)⟩, ⟨259, true, (109483/250000)⟩, ⟨245, true, (378879/1000000)⟩, ⟨239, true, (309223/1000000)⟩, ⟨123, true, (141481/500000)⟩, ⟨58, true, (54577/100000)⟩, ⟨14, true, (513443/1000000)⟩, ⟨38, true, (80627/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨258, true, (408667/1000000)⟩, ⟨259, true, (109483/250000)⟩, ⟨245, true, (378879/1000000)⟩, ⟨239, true, (309223/1000000)⟩, ⟨123, true, (141481/500000)⟩, ⟨58, true, (54577/100000)⟩, ⟨14, true, (513443/1000000)⟩, ⟨38, true, (80627/250000)⟩, ⟨13, true, (292529/1000000)⟩, ⟨34, true, (26407/62500)⟩, ⟨28, true, (159353/500000)⟩, ⟨168, true, (22637/100000)⟩, ⟨257, true, (148229/1000000)⟩, ⟨347, true, (141117/1000000)⟩, ⟨378, true, (26987/200000)⟩, ⟨78, true, (111979/500000)⟩, ⟨17, true, (327443/1000000)⟩, ⟨268, true, (66353/500000)⟩, ⟨689, true, (8289/31250)⟩, ⟨46, true, (5657/40000)⟩, ⟨189, true, (3927/31250)⟩, ⟨149, true, (3257/25000)⟩, ⟨139, true, (40681/250000)⟩, ⟨157, true, (204517/1000000)⟩, ⟨567, true, (26899/250000)⟩, ⟨57, true, (57203/250000)⟩, ⟨248, true, (127099/1000000)⟩, ⟨234, true, (1259/10000)⟩, ⟨126, true, (48481/500000)⟩, ⟨246, true, (160261/1000000)⟩, ⟨56, true, (213563/1000000)⟩, ⟨189, false, (44633285153/100000000000)⟩, ⟨158, false, (30113526787/50000000000)⟩, ⟨459, false, (304650870621/1000000000000)⟩, ⟨138, false, (319081794861/500000000000)⟩, ⟨358, false, (215003/500000)⟩, ⟨134, false, (392086056387/500000000000)⟩, ⟨345, false, (215003/500000)⟩, ⟨128, false, (31801512751/40000000000)⟩, ⟨259, false, (599931/1000000)⟩, ⟨125, false, (138410299119/200000000000)⟩, ⟨249, false, (34473/40000)⟩, ⟨124, false, (33217298017/40000000000)⟩, ⟨16, false, (7418829121/25000000000)⟩, ⟨58, false, (374083581729/500000000000)⟩, ⟨15, false, (12130403057/25000000000)⟩, ⟨14, false, (32869/50000)⟩, ⟨45, false, (150901463793/250000000000)⟩, ⟨38, false, (115177491991/250000000000)⟩, ⟨13, false, (12130403057/25000000000)⟩, ⟨35, false, (369053/500000)⟩, ⟨34, false, (81222715589/125000000000)⟩, ⟨28, false, (218289129363/500000000000)⟩, ⟨12, false, (14479747701/50000000000)⟩, ⟨25, false, (279906965379/500000000000)⟩, ⟨24, false, (137355821577/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (107913943613/500000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (284997/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (292463584937/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (2374006783/20000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (284997/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 22, 24, 25, 26, 27, 28, 29, 30, 31, 36, 39, 40, 43, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 78, 80, 81, 82, 83, 84, 85, 86, 88, 91, 93, 94, 95, 96, 97, 98, 100, 101, 102, 104, 105, 108, 109, 112, 114, 116, 118, 119] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [28, 17, 11], ⟨128, true, (228019/500000)⟩⟩, ⟨.polynomial 49, [18, 73, 19], ⟨289, true, (245477/500000)⟩⟩, ⟨.polynomial 50, [15, 70, 67], ⟨345, true, (327117/1000000)⟩⟩, ⟨.polynomial 51, [71, 17, 60], ⟨358, true, (64187/200000)⟩⟩, ⟨.polynomial 52, [69, 64, 28], ⟨456, true, (73399/250000)⟩⟩, ⟨.polynomial 53, [28, 62, 61], ⟨158, true, (390517/1000000)⟩⟩, ⟨.polynomial 54, [12, 53], ⟨15, true, (210493/1000000)⟩⟩, ⟨.polynomial 55, [68, 38], ⟨489, true, (19659/125000)⟩⟩]
def state6 : List Endpoint := [⟨489, true, (19659/125000)⟩, ⟨15, true, (210493/1000000)⟩, ⟨158, true, (390517/1000000)⟩, ⟨456, true, (73399/250000)⟩, ⟨358, true, (64187/200000)⟩, ⟨345, true, (327117/1000000)⟩, ⟨289, true, (245477/500000)⟩, ⟨128, true, (228019/500000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [5], ⟨135, false, (672883/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [63, 83, 39, 93, 18, 36, 6], ⟨346, true, (104301/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [64, 84, 40, 94, 17, 87, 6], ⟨368, true, (168993/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [63, 28, 90, 95, 17, 87, 72], ⟨146, true, (219333/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,1, true⟩, [63, 2, 31, 94, 20, 18], ⟨16, true, (27431/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [62, 80, 0, 95, 38, 81, 36], ⟨567, true, (35101/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [62, 3, 93, 96, 97, 19], ⟨56, true, (22523/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,4, true⟩, [63, 4, 94, 97, 66, 85], ⟨346, false, (92169/250000)⟩⟩]
def state7 : List Endpoint := [⟨346, false, (92169/250000)⟩, ⟨56, true, (22523/100000)⟩, ⟨567, true, (35101/250000)⟩, ⟨16, true, (27431/200000)⟩, ⟨146, true, (219333/500000)⟩, ⟨368, true, (168993/1000000)⟩, ⟨346, true, (104301/500000)⟩, ⟨135, false, (672883/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [64, 5, 95, 98, 97, 29, 75], ⟨467, true, (102713/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [65, 6, 96, 99, 10, 86, 11], ⟨156, true, (159701/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [66, 7, 97, 100, 98, 40, 38], ⟨169, true, (28417/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [66, 84, 44, 100, 26, 89, 15], ⟨378, true, (4087/25000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [66, 82, 36, 101, 30, 46, 19], ⟨278, true, (200741/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [67, 83, 37, 102, 30, 92], ⟨347, true, (142523/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [64, 10, 50, 51, 64], ⟨126, false, (115753/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [65, 11, 51, 52, 64, 96], ⟨269, false, (4347/20000)⟩⟩]
def state8 : List Endpoint := [⟨269, false, (4347/20000)⟩, ⟨126, false, (115753/500000)⟩, ⟨347, true, (142523/1000000)⟩, ⟨278, true, (200741/1000000)⟩, ⟨378, true, (4087/25000)⟩, ⟨169, true, (28417/250000)⟩, ⟨156, true, (159701/500000)⟩, ⟨467, true, (102713/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [66, 12, 52, 53, 99, 45], ⟨469, true, (391739/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [67, 13, 53, 54, 26, 88, 83], ⟨569, true, (137603/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [67, 1, 98, 55, 111, 32, 106], ⟨16, true, (13837/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [67, 9, 55, 101, 54, 24, 98], ⟨346, true, (215777/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [67, 2, 100, 102, 30, 103], ⟨246, true, (33263/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,8, false⟩, [68, 3, 101, 103, 29, 27], ⟨268, true, (139457/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [69, 4, 102, 104, 72, 96, 51], ⟨146, false, (129829/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,9, true⟩, [70, 5, 103, 105, 72, 94], ⟨469, false, (145053/250000)⟩⟩]
def state9 : List Endpoint := [⟨469, false, (145053/250000)⟩, ⟨146, false, (129829/250000)⟩, ⟨268, true, (139457/1000000)⟩, ⟨246, true, (33263/200000)⟩, ⟨346, true, (215777/1000000)⟩, ⟨16, true, (13837/100000)⟩, ⟨569, true, (137603/500000)⟩, ⟨469, true, (391739/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 5,1, true⟩, [71, 6, 104, 106, 72, 90], ⟨156, false, (18523/40000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 1,8, false⟩, [72, 7, 105, 107, 71, 27, 53], ⟨168, false, (468531/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [71, 99, 102, 12, 112, 5, 108], ⟨267, true, (13607/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [72, 100, 103, 13, 38, 110, 36], ⟨279, true, (4351/10000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,6, false⟩, [73, 101, 104, 14, 103, 24, 18], ⟨167, true, (121399/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [74, 102, 105, 15, 59, 58, 95], ⟨179, true, (58071/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [73, 95, 18, 106, 121, 43], ⟨57, true, (241313/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,4, true⟩, [74, 96, 19, 107, 76, 109], ⟨347, false, (223893/1000000)⟩⟩]
def state10 : List Endpoint := [⟨347, false, (223893/1000000)⟩, ⟨57, true, (241313/1000000)⟩, ⟨179, true, (58071/500000)⟩, ⟨167, true, (121399/500000)⟩, ⟨279, true, (4351/10000)⟩, ⟨267, true, (13607/125000)⟩, ⟨168, false, (468531/1000000)⟩, ⟨156, false, (18523/40000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨347, false, (223893/1000000)⟩, ⟨57, true, (241313/1000000)⟩, ⟨179, true, (58071/500000)⟩, ⟨167, true, (121399/500000)⟩, ⟨279, true, (4351/10000)⟩, ⟨267, true, (13607/125000)⟩, ⟨168, false, (468531/1000000)⟩, ⟨156, false, (18523/40000)⟩, ⟨469, false, (145053/250000)⟩, ⟨146, false, (129829/250000)⟩, ⟨268, true, (139457/1000000)⟩, ⟨246, true, (33263/200000)⟩, ⟨346, true, (215777/1000000)⟩, ⟨16, true, (13837/100000)⟩, ⟨569, true, (137603/500000)⟩, ⟨269, false, (4347/20000)⟩, ⟨126, false, (115753/500000)⟩, ⟨278, true, (200741/1000000)⟩, ⟨378, true, (4087/25000)⟩, ⟨169, true, (28417/250000)⟩, ⟨156, true, (159701/500000)⟩, ⟨467, true, (102713/1000000)⟩, ⟨346, false, (92169/250000)⟩, ⟨56, true, (22523/100000)⟩, ⟨567, true, (35101/250000)⟩, ⟨146, true, (219333/500000)⟩, ⟨368, true, (168993/1000000)⟩, ⟨135, false, (672883/1000000)⟩, ⟨489, true, (19659/125000)⟩, ⟨158, true, (390517/1000000)⟩, ⟨456, true, (73399/250000)⟩, ⟨123, true, (141481/500000)⟩, ⟨14, true, (513443/1000000)⟩, ⟨257, true, (148229/1000000)⟩, ⟨78, true, (111979/500000)⟩, ⟨46, true, (5657/40000)⟩, ⟨149, true, (3257/25000)⟩, ⟨248, true, (127099/1000000)⟩, ⟨234, true, (1259/10000)⟩, ⟨126, true, (48481/500000)⟩, ⟨158, false, (30113526787/50000000000)⟩, ⟨459, false, (304650870621/1000000000000)⟩, ⟨138, false, (319081794861/500000000000)⟩, ⟨358, false, (215003/500000)⟩, ⟨134, false, (392086056387/500000000000)⟩, ⟨345, false, (215003/500000)⟩, ⟨128, false, (31801512751/40000000000)⟩, ⟨259, false, (599931/1000000)⟩, ⟨125, false, (138410299119/200000000000)⟩, ⟨249, false, (34473/40000)⟩, ⟨124, false, (33217298017/40000000000)⟩, ⟨16, false, (7418829121/25000000000)⟩, ⟨58, false, (374083581729/500000000000)⟩, ⟨15, false, (12130403057/25000000000)⟩, ⟨14, false, (32869/50000)⟩, ⟨45, false, (150901463793/250000000000)⟩, ⟨38, false, (115177491991/250000000000)⟩, ⟨35, false, (369053/500000)⟩, ⟨28, false, (218289129363/500000000000)⟩, ⟨12, false, (14479747701/50000000000)⟩, ⟨25, false, (279906965379/500000000000)⟩, ⟨24, false, (137355821577/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (107913943613/500000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (284997/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (2374006783/20000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (284997/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 31, 32, 34, 35, 44, 46, 52, 55, 59, 61, 66, 67, 68, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 106, 107, 108, 109, 110, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [43, 63, 18, 72, 73, 29], ⟨157, true, (41547/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [10, 4, 22, 68, 39, 32, 81], ⟨237, true, (145953/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [11, 5, 23, 69, 80, 13], ⟨247, true, (83523/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [12, 6, 24, 70, 53, 19], ⟨127, false, (558929/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [13, 7, 25, 71, 53, 80, 19], ⟨279, false, (276239/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, false⟩, [14, 8, 26, 72, 49, 76], ⟨137, false, (47199/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, false⟩, [15, 9, 27, 73, 76, 36], ⟨457, true, (19053/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [16, 10, 28, 74, 16], ⟨167, false, (323603/1000000)⟩⟩]
def state11 : List Endpoint := [⟨167, false, (323603/1000000)⟩, ⟨457, true, (19053/200000)⟩, ⟨137, false, (47199/100000)⟩, ⟨279, false, (276239/500000)⟩, ⟨127, false, (558929/1000000)⟩, ⟨247, true, (83523/500000)⟩, ⟨237, true, (145953/1000000)⟩, ⟨157, true, (41547/200000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [48, 70, 71, 7, 31, 21, 89], ⟨67, true, (15053/125000)⟩⟩, ⟨.polynomial 57, [14, 30], ⟨124, true, (718419/1000000)⟩⟩, ⟨.polynomial 58, [15, 31], ⟨249, true, (718419/1000000)⟩⟩, ⟨.polynomial 59, [97, 2, 16], ⟨27, true, (8057/25000)⟩⟩, ⟨.polynomial 60, [98, 93, 22], ⟨28, true, (325457/1000000)⟩⟩, ⟨.polynomial 61, [97, 48, 25], ⟨34, true, (225101/500000)⟩⟩, ⟨.polynomial 62, [98, 27, 85], ⟨13, true, (32437/100000)⟩⟩, ⟨.polynomial 0, [99, 96, 41], ⟨38, true, (354993/1000000)⟩⟩]
def state12 : List Endpoint := [⟨38, true, (354993/1000000)⟩, ⟨13, true, (32437/100000)⟩, ⟨34, true, (225101/500000)⟩, ⟨28, true, (325457/1000000)⟩, ⟨27, true, (8057/25000)⟩, ⟨249, true, (718419/1000000)⟩, ⟨124, true, (718419/1000000)⟩, ⟨67, true, (15053/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 63, [17, 50, 79], ⟨58, true, (558271/1000000)⟩⟩, ⟨.polynomial 64, [14, 50, 10], ⟨245, true, (20527/50000)⟩⟩, ⟨.polynomial 65, [95, 57, 38], ⟨125, true, (127341/250000)⟩⟩, ⟨.polynomial 66, [52, 36, 82], ⟨258, true, (44197/100000)⟩⟩, ⟨.polynomial 1, [97, 95, 34], ⟨259, true, (230603/500000)⟩⟩, ⟨.polynomial 67, [60, 26, 24], ⟨127, true, (56077/125000)⟩⟩, ⟨.polynomial 68, [94, 40, 85], ⟨358, true, (8737/25000)⟩⟩, ⟨.polynomial 3, [22, 86, 85], ⟨158, true, (78747/200000)⟩⟩]
def state13 : List Endpoint := [⟨158, true, (78747/200000)⟩, ⟨358, true, (8737/25000)⟩, ⟨127, true, (56077/125000)⟩, ⟨259, true, (230603/500000)⟩, ⟨258, true, (44197/100000)⟩, ⟨125, true, (127341/250000)⟩, ⟨245, true, (20527/50000)⟩, ⟨58, true, (558271/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 4, [109, 105, 108, 7, 80], ⟨56, true, (113877/500000)⟩⟩, ⟨.polynomial 69, [56, 62, 104, 15, 71], ⟨234, true, (129273/1000000)⟩⟩, ⟨.polynomial 7, [8, 101, 15, 103, 73], ⟨246, true, (5469/31250)⟩⟩, ⟨.polynomial 8, [17, 102, 0, 103, 76], ⟨126, true, (101629/1000000)⟩⟩, ⟨.polynomial 70, [13, 5, 12, 101, 85], ⟨138, true, (213861/500000)⟩⟩, ⟨.polynomial 12, [60, 6, 108, 102, 71], ⟨235, true, (9521/40000)⟩⟩, ⟨.polynomial 15, [16, 95, 113, 104, 30], ⟨48, true, (225633/1000000)⟩⟩, ⟨.polynomial 16, [5, 97, 21, 105, 75], ⟨248, true, (26239/200000)⟩⟩]
def state14 : List Endpoint := [⟨248, true, (26239/200000)⟩, ⟨48, true, (225633/1000000)⟩, ⟨235, true, (9521/40000)⟩, ⟨138, true, (213861/500000)⟩, ⟨126, true, (101629/1000000)⟩, ⟨246, true, (5469/31250)⟩, ⟨234, true, (129273/1000000)⟩, ⟨56, true, (113877/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 17, [117, 95, 15, 104, 75], ⟨57, true, (15251/62500)⟩⟩, ⟨.polynomial 19, [106, 96, 105, 9, 76], ⟨157, true, (208431/1000000)⟩⟩, ⟨.polynomial 71, [121, 70, 116, 24, 88], ⟨129, true, (60033/500000)⟩⟩, ⟨.polynomial 72, [20, 101, 67, 6, 79], ⟨18, true, (395461/1000000)⟩⟩, ⟨.polynomial 20, [21, 100, 118, 109, 89], ⟨139, true, (8571/50000)⟩⟩, ⟨.polynomial 22, [8, 101, 0, 13, 64], ⟨189, true, (159421/1000000)⟩⟩, ⟨.polynomial 73, [108, 57, 63, 102, 45], ⟨149, true, (5643/40000)⟩⟩, ⟨.polynomial 74, [123, 64, 74, 110, 61], ⟨16, true, (14633/100000)⟩⟩]
def state15 : List Endpoint := [⟨16, true, (14633/100000)⟩, ⟨149, true, (5643/40000)⟩, ⟨189, true, (159421/1000000)⟩, ⟨139, true, (8571/50000)⟩, ⟨18, true, (395461/1000000)⟩, ⟨129, true, (60033/500000)⟩, ⟨157, true, (208431/1000000)⟩, ⟨57, true, (15251/62500)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨16, true, (14633/100000)⟩, ⟨149, true, (5643/40000)⟩, ⟨189, true, (159421/1000000)⟩, ⟨139, true, (8571/50000)⟩, ⟨18, true, (395461/1000000)⟩, ⟨129, true, (60033/500000)⟩, ⟨157, true, (208431/1000000)⟩, ⟨57, true, (15251/62500)⟩, ⟨248, true, (26239/200000)⟩, ⟨48, true, (225633/1000000)⟩, ⟨235, true, (9521/40000)⟩, ⟨138, true, (213861/500000)⟩, ⟨126, true, (101629/1000000)⟩, ⟨234, true, (129273/1000000)⟩, ⟨56, true, (113877/500000)⟩, ⟨158, true, (78747/200000)⟩, ⟨358, true, (8737/25000)⟩, ⟨127, true, (56077/125000)⟩, ⟨259, true, (230603/500000)⟩, ⟨258, true, (44197/100000)⟩, ⟨125, true, (127341/250000)⟩, ⟨58, true, (558271/1000000)⟩, ⟨38, true, (354993/1000000)⟩, ⟨13, true, (32437/100000)⟩, ⟨28, true, (325457/1000000)⟩, ⟨27, true, (8057/25000)⟩, ⟨249, true, (718419/1000000)⟩, ⟨124, true, (718419/1000000)⟩, ⟨67, true, (15053/125000)⟩, ⟨167, false, (323603/1000000)⟩, ⟨137, false, (47199/100000)⟩, ⟨279, false, (276239/500000)⟩, ⟨127, false, (558929/1000000)⟩, ⟨237, true, (145953/1000000)⟩, ⟨347, false, (223893/1000000)⟩, ⟨179, true, (58071/500000)⟩, ⟨279, true, (4351/10000)⟩, ⟨267, true, (13607/125000)⟩, ⟨168, false, (468531/1000000)⟩, ⟨156, false, (18523/40000)⟩, ⟨469, false, (145053/250000)⟩, ⟨146, false, (129829/250000)⟩, ⟨169, true, (28417/250000)⟩, ⟨467, true, (102713/1000000)⟩, ⟨567, true, (35101/250000)⟩, ⟨146, true, (219333/500000)⟩, ⟨135, false, (672883/1000000)⟩, ⟨489, true, (19659/125000)⟩, ⟨123, true, (141481/500000)⟩, ⟨14, true, (513443/1000000)⟩, ⟨78, true, (111979/500000)⟩, ⟨459, false, (304650870621/1000000000000)⟩, ⟨358, false, (215003/500000)⟩, ⟨134, false, (392086056387/500000000000)⟩, ⟨345, false, (215003/500000)⟩, ⟨128, false, (31801512751/40000000000)⟩, ⟨259, false, (599931/1000000)⟩, ⟨125, false, (138410299119/200000000000)⟩, ⟨249, false, (34473/40000)⟩, ⟨124, false, (33217298017/40000000000)⟩, ⟨16, false, (7418829121/25000000000)⟩, ⟨58, false, (374083581729/500000000000)⟩, ⟨14, false, (32869/50000)⟩, ⟨45, false, (150901463793/250000000000)⟩, ⟨38, false, (115177491991/250000000000)⟩, ⟨28, false, (218289129363/500000000000)⟩, ⟨12, false, (14479747701/50000000000)⟩, ⟨25, false, (279906965379/500000000000)⟩, ⟨24, false, (137355821577/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (107913943613/500000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (284997/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (284997/500000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 28, 29, 30, 31, 32, 34, 35, 36, 38, 40, 42, 44, 45, 46, 47, 48, 49, 59, 61, 64, 65, 67, 68, 71, 72, 74, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 119, 120, 121, 122, 123, 124, 125, 126] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 75, [12, 43, 37, 45, 29], ⟨246, true, (179819/1000000)⟩⟩, ⟨.polynomial 76, [0, 43, 83, 46, 41], ⟨126, true, (5277/50000)⟩⟩, ⟨.polynomial 77, [19, 45, 39, 76, 31], ⟨247, true, (43419/250000)⟩⟩, ⟨.polynomial 78, [77, 47, 46, 9, 32], ⟨457, true, (106507/1000000)⟩⟩, ⟨.polynomial 79, [14, 90, 87, 26, 89, 25, 69], ⟨356, true, (245247/1000000)⟩⟩, ⟨.polynomial 80, [90, 55, 42, 27, 38, 91, 70], ⟨367, true, (10457/62500)⟩⟩, ⟨.polynomial 81, [7, 30, 11, 15, 32, 10, 65], ⟨89, true, (43003/100000)⟩⟩, ⟨.polynomial 82, [27, 93, 5, 28, 90, 11, 72], ⟨156, true, (40963/125000)⟩⟩]
def state16 : List Endpoint := [⟨156, true, (40963/125000)⟩, ⟨89, true, (43003/100000)⟩, ⟨367, true, (10457/62500)⟩, ⟨356, true, (245247/1000000)⟩, ⟨457, true, (106507/1000000)⟩, ⟨247, true, (43419/250000)⟩, ⟨126, true, (5277/50000)⟩, ⟨246, true, (179819/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 24, [91, 1, 90, 29, 26, 94, 73], ⟨569, true, (154387/500000)⟩⟩, ⟨.polynomial 83, [46, 2, 45, 95, 91, 59, 74], ⟨679, true, (49523/200000)⟩⟩, ⟨.polynomial 27, [99, 29, 96, 20, 32, 93, 77], ⟨368, true, (171939/1000000)⟩⟩, ⟨.polynomial 84, [26, 96, 22, 94, 27, 9, 57], ⟨268, true, (168349/1000000)⟩⟩, ⟨.polynomial 85, [90, 48, 54, 45, 15, 49, 44], ⟨369, true, (135463/1000000)⟩⟩, ⟨.polynomial 29, [62, 92, 87, 103, 101, 93, 67], ⟨17, true, (357597/1000000)⟩⟩, ⟨.polynomial 30, [102, 30, 86, 104, 23, 93, 68], ⟨78, true, (247659/1000000)⟩⟩, ⟨.polynomial 86, [60, 94, 58, 95, 89, 10, 69], ⟨167, true, (56813/200000)⟩⟩]
def state17 : List Endpoint := [⟨167, true, (56813/200000)⟩, ⟨78, true, (247659/1000000)⟩, ⟨17, true, (357597/1000000)⟩, ⟨369, true, (135463/1000000)⟩, ⟨268, true, (168349/1000000)⟩, ⟨368, true, (171939/1000000)⟩, ⟨679, true, (49523/200000)⟩, ⟨569, true, (154387/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 86, [61, 95, 59, 96, 90, 11, 45], ⟨345, true, (377467/1000000)⟩⟩, ⟨.polynomial 87, [1, 98, 60, 28, 91, 6, 58], ⟨378, true, (166259/1000000)⟩⟩, ⟨.polynomial 32, [108, 90, 34, 106, 40, 14, 79], ⟨347, true, (164829/1000000)⟩⟩, ⟨.polynomial 88, [42, 91, 30, 107, 41, 93, 53], ⟨18, true, (459857/1000000)⟩⟩, ⟨.polynomial 89, [62, 16, 11, 94, 91, 63, 59], ⟨479, true, (108783/1000000)⟩⟩, ⟨.polynomial 34, [34, 27, 48, 100, 69, 17, 74], ⟨257, true, (78997/500000)⟩⟩, ⟨.polynomial 90, [103, 20, 30, 100, 106, 67, 60], ⟨234, true, (67031/500000)⟩⟩, ⟨.polynomial 91, [113, 92, 39, 9, 45, 29, 84], ⟨137, true, (84197/250000)⟩⟩]
def state18 : List Endpoint := [⟨137, true, (84197/250000)⟩, ⟨234, true, (67031/500000)⟩, ⟨257, true, (78997/500000)⟩, ⟨479, true, (108783/1000000)⟩, ⟨18, true, (459857/1000000)⟩, ⟨347, true, (164829/1000000)⟩, ⟨378, true, (166259/1000000)⟩, ⟨345, true, (377467/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨137, true, (84197/250000)⟩, ⟨234, true, (67031/500000)⟩, ⟨257, true, (78997/500000)⟩, ⟨479, true, (108783/1000000)⟩, ⟨18, true, (459857/1000000)⟩, ⟨347, true, (164829/1000000)⟩, ⟨378, true, (166259/1000000)⟩, ⟨345, true, (377467/1000000)⟩, ⟨167, true, (56813/200000)⟩, ⟨78, true, (247659/1000000)⟩, ⟨17, true, (357597/1000000)⟩, ⟨369, true, (135463/1000000)⟩, ⟨268, true, (168349/1000000)⟩, ⟨368, true, (171939/1000000)⟩, ⟨679, true, (49523/200000)⟩, ⟨569, true, (154387/500000)⟩, ⟨156, true, (40963/125000)⟩, ⟨367, true, (10457/62500)⟩, ⟨457, true, (106507/1000000)⟩, ⟨247, true, (43419/250000)⟩, ⟨126, true, (5277/50000)⟩, ⟨246, true, (179819/1000000)⟩, ⟨16, true, (14633/100000)⟩, ⟨149, true, (5643/40000)⟩, ⟨189, true, (159421/1000000)⟩, ⟨139, true, (8571/50000)⟩, ⟨129, true, (60033/500000)⟩, ⟨157, true, (208431/1000000)⟩, ⟨57, true, (15251/62500)⟩, ⟨138, true, (213861/500000)⟩, ⟨56, true, (113877/500000)⟩, ⟨127, true, (56077/125000)⟩, ⟨27, true, (8057/25000)⟩, ⟨67, true, (15053/125000)⟩, ⟨167, false, (323603/1000000)⟩, ⟨137, false, (47199/100000)⟩, ⟨279, false, (276239/500000)⟩, ⟨127, false, (558929/1000000)⟩, ⟨179, true, (58071/500000)⟩, ⟨267, true, (13607/125000)⟩, ⟨467, true, (102713/1000000)⟩, ⟨567, true, (35101/250000)⟩, ⟨146, true, (219333/500000)⟩, ⟨489, true, (19659/125000)⟩, ⟨459, false, (304650870621/1000000000000)⟩, ⟨358, false, (215003/500000)⟩, ⟨134, false, (392086056387/500000000000)⟩, ⟨345, false, (215003/500000)⟩, ⟨128, false, (31801512751/40000000000)⟩, ⟨259, false, (599931/1000000)⟩, ⟨125, false, (138410299119/200000000000)⟩, ⟨249, false, (34473/40000)⟩, ⟨124, false, (33217298017/40000000000)⟩, ⟨16, false, (7418829121/25000000000)⟩, ⟨14, false, (32869/50000)⟩, ⟨45, false, (150901463793/250000000000)⟩, ⟨38, false, (115177491991/250000000000)⟩, ⟨28, false, (218289129363/500000000000)⟩, ⟨12, false, (14479747701/50000000000)⟩, ⟨25, false, (279906965379/500000000000)⟩, ⟨24, false, (137355821577/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (107913943613/500000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (284997/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (284997/500000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 35, 38, 41, 49, 52, 53, 54, 55, 56, 59, 61, 67, 68, 69, 71, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 92, [1, 61, 73, 31, 76, 66, 35], ⟨248, true, (66567/500000)⟩⟩, ⟨.polynomial 93, [33, 11, 38], ⟨12, true, (30237/250000)⟩⟩, ⟨.polynomial 39, [83, 24, 72], ⟨13, true, (33233/100000)⟩⟩, ⟨.polynomial 94, [84, 36, 20], ⟨37, true, (5949/15625)⟩⟩, ⟨.polynomial 40, [85, 82, 17], ⟨38, true, (357939/1000000)⟩⟩, ⟨.polynomial 41, [85, 15, 71], ⟨14, true, (543597/1000000)⟩⟩, ⟨.polynomial 42, [34, 15, 68], ⟨58, true, (23387/40000)⟩⟩, ⟨.polynomial 43, [84, 27, 77], ⟨123, true, (14577/50000)⟩⟩]
def state19 : List Endpoint := [⟨123, true, (14577/50000)⟩, ⟨58, true, (23387/40000)⟩, ⟨14, true, (543597/1000000)⟩, ⟨38, true, (357939/1000000)⟩, ⟨37, true, (5949/15625)⟩, ⟨13, true, (33233/100000)⟩, ⟨12, true, (30237/250000)⟩, ⟨248, true, (66567/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 44, [85, 82, 19], ⟨239, true, (321463/1000000)⟩⟩, ⟨.polynomial 95, [30, 29, 51], ⟨124, true, (28961/40000)⟩⟩, ⟨.polynomial 96, [85, 30, 26], ⟨125, true, (131561/250000)⟩⟩, ⟨.polynomial 46, [86, 85, 26], ⟨259, true, (247387/500000)⟩⟩, ⟨.polynomial 97, [49, 51, 20], ⟨126, false, (20751/125000)⟩⟩, ⟨.polynomial 97, [33, 52, 21], ⟨127, true, (498461/1000000)⟩⟩, ⟨.polynomial 98, [53, 88, 28], ⟨279, true, (449471/1000000)⟩⟩, ⟨.polynomial 99, [20, 15, 81], ⟨134, true, (594617/1000000)⟩⟩]
def state20 : List Endpoint := [⟨134, true, (594617/1000000)⟩, ⟨279, true, (449471/1000000)⟩, ⟨127, true, (498461/1000000)⟩, ⟨126, false, (20751/125000)⟩, ⟨259, true, (247387/500000)⟩, ⟨125, true, (131561/250000)⟩, ⟨124, true, (28961/40000)⟩, ⟨239, true, (321463/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 51, [87, 22, 78], ⟨358, true, (352259/1000000)⟩⟩, ⟨.polynomial 52, [35, 57, 58], ⟨456, true, (43703/125000)⟩⟩, ⟨.polynomial 100, [84, 58, 26], ⟨146, true, (239889/500000)⟩⟩, ⟨.polynomial 101, [59, 22, 33], ⟨469, true, (459111/1000000)⟩⟩, ⟨.polynomial 53, [47, 82, 81], ⟨158, true, (394431/1000000)⟩⟩, ⟨.polynomial 102, [55, 74], ⟨17, false, (56979/125000)⟩⟩, ⟨.polynomial 56, [29], ⟨135, false, (622533/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [82, 98, 53, 106, 18, 99, 6], ⟨368, true, (180083/1000000)⟩⟩]
def state21 : List Endpoint := [⟨368, true, (180083/1000000)⟩, ⟨135, false, (622533/1000000)⟩, ⟨17, false, (56979/125000)⟩, ⟨158, true, (394431/1000000)⟩, ⟨469, true, (459111/1000000)⟩, ⟨146, true, (239889/500000)⟩, ⟨456, true, (43703/125000)⟩, ⟨358, true, (352259/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [81, 36, 102, 107, 104, 43, 88], ⟨467, true, (22037/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,1, true⟩, [81, 1, 103, 106, 22, 29], ⟨16, true, (19989/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,7, true⟩, [82, 2, 104, 107, 22, 35], ⟨67, true, (126849/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [83, 3, 105, 108, 106, 52, 51], ⟨169, true, (122237/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [83, 46, 56, 108, 23, 101, 11], ⟨378, true, (179693/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, false⟩, [81, 10, 49, 50, 18, 98], ⟨156, true, (41433/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [82, 11, 50, 51, 18, 97, 93], ⟨569, true, (162561/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [81, 1, 51, 106, 32, 38, 15], ⟨346, true, (14567/62500)⟩⟩]
def state22 : List Endpoint := [⟨346, true, (14567/62500)⟩, ⟨569, true, (162561/500000)⟩, ⟨156, true, (41433/125000)⟩, ⟨378, true, (179693/1000000)⟩, ⟨169, true, (122237/1000000)⟩, ⟨67, true, (126849/1000000)⟩, ⟨16, true, (19989/125000)⟩, ⟨467, true, (22037/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨346, true, (14567/62500)⟩, ⟨569, true, (162561/500000)⟩, ⟨378, true, (179693/1000000)⟩, ⟨169, true, (122237/1000000)⟩, ⟨67, true, (126849/1000000)⟩, ⟨16, true, (19989/125000)⟩, ⟨467, true, (22037/200000)⟩, ⟨368, true, (180083/1000000)⟩, ⟨135, false, (622533/1000000)⟩, ⟨17, false, (56979/125000)⟩, ⟨158, true, (394431/1000000)⟩, ⟨469, true, (459111/1000000)⟩, ⟨146, true, (239889/500000)⟩, ⟨456, true, (43703/125000)⟩, ⟨134, true, (594617/1000000)⟩, ⟨279, true, (449471/1000000)⟩, ⟨127, true, (498461/1000000)⟩, ⟨126, false, (20751/125000)⟩, ⟨124, true, (28961/40000)⟩, ⟨239, true, (321463/1000000)⟩, ⟨123, true, (14577/50000)⟩, ⟨58, true, (23387/40000)⟩, ⟨14, true, (543597/1000000)⟩, ⟨12, true, (30237/250000)⟩, ⟨248, true, (66567/500000)⟩, ⟨234, true, (67031/500000)⟩, ⟨257, true, (78997/500000)⟩, ⟨18, true, (459857/1000000)⟩, ⟨347, true, (164829/1000000)⟩, ⟨167, true, (56813/200000)⟩, ⟨78, true, (247659/1000000)⟩, ⟨369, true, (135463/1000000)⟩, ⟨367, true, (10457/62500)⟩, ⟨457, true, (106507/1000000)⟩, ⟨126, true, (5277/50000)⟩, ⟨246, true, (179819/1000000)⟩, ⟨149, true, (5643/40000)⟩, ⟨189, true, (159421/1000000)⟩, ⟨139, true, (8571/50000)⟩, ⟨129, true, (60033/500000)⟩, ⟨138, true, (213861/500000)⟩, ⟨279, false, (276239/500000)⟩, ⟨127, false, (558929/1000000)⟩, ⟨179, true, (58071/500000)⟩, ⟨267, true, (13607/125000)⟩, ⟨489, true, (19659/125000)⟩, ⟨459, false, (304650870621/1000000000000)⟩, ⟨358, false, (215003/500000)⟩, ⟨134, false, (392086056387/500000000000)⟩, ⟨345, false, (215003/500000)⟩, ⟨128, false, (31801512751/40000000000)⟩, ⟨259, false, (599931/1000000)⟩, ⟨249, false, (34473/40000)⟩, ⟨124, false, (33217298017/40000000000)⟩, ⟨14, false, (32869/50000)⟩, ⟨38, false, (115177491991/250000000000)⟩, ⟨28, false, (218289129363/500000000000)⟩, ⟨12, false, (14479747701/50000000000)⟩, ⟨24, false, (137355821577/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (107913943613/500000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (284997/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (284997/500000)⟩]
theorem retainChecked23 : references state22 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 22, 23, 24, 25, 26, 30, 31, 33, 34, 36, 37, 40, 41, 43, 49, 50, 52, 53, 55, 56, 57, 58, 61, 68, 69, 70, 71, 75, 76, 77, 78, 79, 80, 81, 83, 84, 86, 88, 89, 90, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [51, 1, 71, 72, 53, 66, 36], ⟨146, false, (517643/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 0,1, false⟩, [43, 30, 45, 35, 58, 10], ⟨16, false, (282569/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,9, false⟩, [44, 31, 46, 36, 41, 43], ⟨269, false, (140709/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 7,9, false⟩, [45, 32, 47, 37, 18, 46], ⟨679, true, (125527/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,1, true⟩, [45, 0, 75, 48, 20, 43], ⟨126, true, (26891/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [54, 38, 73, 33, 79, 40, 77], ⟨267, true, (3493/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, true⟩, [55, 39, 74, 34, 20, 75], ⟨137, true, (34709/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [56, 40, 75, 35, 38, 18, 8], ⟨679, true, (3477/12500)⟩⟩]
def state23 : List Endpoint := [⟨679, true, (3477/12500)⟩, ⟨137, true, (34709/100000)⟩, ⟨267, true, (3493/31250)⟩, ⟨126, true, (26891/250000)⟩, ⟨679, true, (125527/500000)⟩, ⟨269, false, (140709/1000000)⟩, ⟨16, false, (282569/1000000)⟩, ⟨146, false, (517643/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [55, 68, 10, 76, 87, 29], ⟨57, true, (249727/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [56, 69, 11, 77, 78, 19], ⟨157, true, (104291/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 1,9, true⟩, [57, 70, 12, 78, 48, 71, 47], ⟨179, true, (4973/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, false⟩, [10, 40, 17, 74, 65, 9], ⟨17, false, (7033/15625)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [11, 41, 18, 75, 37, 32, 86], ⟨237, true, (78897/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [12, 42, 19, 76, 31, 48], ⟨247, true, (186421/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [13, 43, 20, 77, 67, 31], ⟨127, false, (534297/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [14, 44, 21, 78, 67, 54, 12], ⟨279, false, (104653/200000)⟩⟩]
def state24 : List Endpoint := [⟨279, false, (104653/200000)⟩, ⟨127, false, (534297/1000000)⟩, ⟨247, true, (186421/1000000)⟩, ⟨237, true, (78897/500000)⟩, ⟨17, false, (7033/15625)⟩, ⟨179, true, (4973/40000)⟩, ⟨157, true, (104291/500000)⟩, ⟨57, true, (249727/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [15, 45, 22, 79, 30, 16], ⟨347, true, (168443/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [16, 46, 23, 80, 87, 57, 24], ⟨378, true, (179893/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, false⟩, [17, 47, 24, 81, 84, 31], ⟨457, true, (54377/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [18, 48, 25, 82, 18], ⟨167, false, (157229/500000)⟩⟩, ⟨.polynomial 62, [98, 25, 87], ⟨13, true, (43239/125000)⟩⟩, ⟨.polynomial 103, [99, 25, 53], ⟨37, true, (387161/1000000)⟩⟩, ⟨.polynomial 0, [100, 97, 29], ⟨38, true, (366083/1000000)⟩⟩, ⟨.polynomial 63, [14, 53, 83], ⟨58, true, (295193/500000)⟩⟩]
def state25 : List Endpoint := [⟨58, true, (295193/500000)⟩, ⟨38, true, (366083/1000000)⟩, ⟨37, true, (387161/1000000)⟩, ⟨13, true, (43239/125000)⟩, ⟨167, false, (157229/500000)⟩, ⟨457, true, (54377/500000)⟩, ⟨378, true, (179893/1000000)⟩, ⟨347, true, (168443/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨58, true, (295193/500000)⟩, ⟨38, true, (366083/1000000)⟩, ⟨37, true, (387161/1000000)⟩, ⟨13, true, (43239/125000)⟩, ⟨167, false, (157229/500000)⟩, ⟨457, true, (54377/500000)⟩, ⟨378, true, (179893/1000000)⟩, ⟨347, true, (168443/1000000)⟩, ⟨279, false, (104653/200000)⟩, ⟨127, false, (534297/1000000)⟩, ⟨247, true, (186421/1000000)⟩, ⟨237, true, (78897/500000)⟩, ⟨17, false, (7033/15625)⟩, ⟨179, true, (4973/40000)⟩, ⟨157, true, (104291/500000)⟩, ⟨679, true, (3477/12500)⟩, ⟨137, true, (34709/100000)⟩, ⟨267, true, (3493/31250)⟩, ⟨126, true, (26891/250000)⟩, ⟨569, true, (162561/500000)⟩, ⟨169, true, (122237/1000000)⟩, ⟨467, true, (22037/200000)⟩, ⟨135, false, (622533/1000000)⟩, ⟨146, true, (239889/500000)⟩, ⟨127, true, (498461/1000000)⟩, ⟨239, true, (321463/1000000)⟩, ⟨14, true, (543597/1000000)⟩, ⟨12, true, (30237/250000)⟩, ⟨248, true, (66567/500000)⟩, ⟨257, true, (78997/500000)⟩, ⟨18, true, (459857/1000000)⟩, ⟨167, true, (56813/200000)⟩, ⟨78, true, (247659/1000000)⟩, ⟨367, true, (10457/62500)⟩, ⟨129, true, (60033/500000)⟩, ⟨489, true, (19659/125000)⟩, ⟨459, false, (304650870621/1000000000000)⟩, ⟨134, false, (392086056387/500000000000)⟩, ⟨345, false, (215003/500000)⟩, ⟨128, false, (31801512751/40000000000)⟩, ⟨249, false, (34473/40000)⟩, ⟨124, false, (33217298017/40000000000)⟩, ⟨38, false, (115177491991/250000000000)⟩, ⟨28, false, (218289129363/500000000000)⟩, ⟨12, false, (14479747701/50000000000)⟩, ⟨24, false, (137355821577/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (284997/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 25, 27, 30, 32, 36, 40, 43, 46, 47, 48, 50, 51, 53, 54, 56, 63, 69, 70, 72, 73, 74, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 104, [60, 18, 53], ⟨123, true, (73391/250000)⟩⟩, ⟨.polynomial 64, [11, 30, 6], ⟨245, true, (453169/1000000)⟩⟩, ⟨.polynomial 105, [43, 20, 25], ⟨246, false, (243091/1000000)⟩⟩, ⟨.polynomial 106, [13, 27, 53], ⟨124, true, (388941/500000)⟩⟩, ⟨.polynomial 1, [62, 61, 23], ⟨259, true, (255561/500000)⟩⟩, ⟨.polynomial 67, [23, 22, 36], ⟨127, true, (100681/200000)⟩⟩, ⟨.polynomial 67, [15, 23, 37], ⟨126, false, (17307/125000)⟩⟩, ⟨.polynomial 107, [24, 64, 22], ⟨279, true, (60367/125000)⟩⟩]
def state26 : List Endpoint := [⟨279, true, (60367/125000)⟩, ⟨126, false, (17307/125000)⟩, ⟨127, true, (100681/200000)⟩, ⟨259, true, (255561/500000)⟩, ⟨124, true, (388941/500000)⟩, ⟨246, false, (243091/1000000)⟩, ⟨245, true, (453169/1000000)⟩, ⟨123, true, (73391/250000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 107, [16, 25, 65], ⟨679, false, (318489/1000000)⟩⟩, ⟨.polynomial 108, [16, 25, 59], ⟨134, true, (608533/1000000)⟩⟩, ⟨.polynomial 68, [64, 16, 57], ⟨358, true, (365893/1000000)⟩⟩, ⟨.polynomial 109, [61, 32, 42], ⟨146, true, (1949/4000)⟩⟩, ⟨.polynomial 3, [26, 59, 58], ⟨158, true, (197291/500000)⟩⟩, ⟨.polynomial 5, [16, 74, 77, 43, 55], ⟨16, true, (81327/500000)⟩⟩, ⟨.polynomial 110, [78, 46, 16, 75, 56], ⟨67, true, (64073/500000)⟩⟩, ⟨.polynomial 69, [14, 43, 74, 11, 54], ⟨234, true, (17519/125000)⟩⟩]
def state27 : List Endpoint := [⟨234, true, (17519/125000)⟩, ⟨67, true, (64073/500000)⟩, ⟨16, true, (81327/500000)⟩, ⟨158, true, (197291/500000)⟩, ⟨146, true, (1949/4000)⟩, ⟨358, true, (365893/1000000)⟩, ⟨134, true, (608533/1000000)⟩, ⟨679, false, (318489/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 111, [27, 73, 41, 33, 24], ⟨236, true, (96713/1000000)⟩⟩, ⟨.polynomial 112, [11, 74, 51, 34, 25], ⟨126, true, (115117/1000000)⟩⟩, ⟨.polynomial 16, [2, 67, 14, 74, 55], ⟨248, true, (71059/500000)⟩⟩, ⟨.polynomial 113, [46, 32, 81, 13, 31], ⟨129, true, (68709/500000)⟩⟩, ⟨.polynomial 114, [6, 37, 5, 2, 24], ⟨26, true, (13091/125000)⟩⟩, ⟨.polynomial 115, [0, 41, 7, 78, 14], ⟨69, true, (201713/1000000)⟩⟩, ⟨.polynomial 116, [7, 79, 0, 39, 13], ⟨26, true, (108211/1000000)⟩⟩, ⟨.polynomial 117, [6, 43, 80, 76, 16], ⟨369, true, (147851/1000000)⟩⟩]
def state28 : List Endpoint := [⟨369, true, (147851/1000000)⟩, ⟨26, true, (108211/1000000)⟩, ⟨69, true, (201713/1000000)⟩, ⟨26, true, (13091/125000)⟩, ⟨129, true, (68709/500000)⟩, ⟨248, true, (71059/500000)⟩, ⟨126, true, (115117/1000000)⟩, ⟨236, true, (96713/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨369, true, (147851/1000000)⟩, ⟨26, true, (108211/1000000)⟩, ⟨129, true, (68709/500000)⟩, ⟨248, true, (71059/500000)⟩, ⟨126, true, (115117/1000000)⟩, ⟨234, true, (17519/125000)⟩, ⟨16, true, (81327/500000)⟩, ⟨158, true, (197291/500000)⟩, ⟨146, true, (1949/4000)⟩, ⟨358, true, (365893/1000000)⟩, ⟨134, true, (608533/1000000)⟩, ⟨679, false, (318489/1000000)⟩, ⟨279, true, (60367/125000)⟩, ⟨126, false, (17307/125000)⟩, ⟨127, true, (100681/200000)⟩, ⟨259, true, (255561/500000)⟩, ⟨246, false, (243091/1000000)⟩, ⟨245, true, (453169/1000000)⟩, ⟨58, true, (295193/500000)⟩, ⟨38, true, (366083/1000000)⟩, ⟨167, false, (157229/500000)⟩, ⟨127, false, (534297/1000000)⟩, ⟨179, true, (4973/40000)⟩, ⟨267, true, (3493/31250)⟩, ⟨169, true, (122237/1000000)⟩, ⟨467, true, (22037/200000)⟩, ⟨135, false, (622533/1000000)⟩, ⟨14, true, (543597/1000000)⟩, ⟨18, true, (459857/1000000)⟩, ⟨167, true, (56813/200000)⟩, ⟨78, true, (247659/1000000)⟩, ⟨367, true, (10457/62500)⟩, ⟨489, true, (19659/125000)⟩, ⟨459, false, (304650870621/1000000000000)⟩, ⟨345, false, (215003/500000)⟩, ⟨249, false, (34473/40000)⟩, ⟨28, false, (218289129363/500000000000)⟩, ⟨12, false, (14479747701/50000000000)⟩, ⟨24, false, (137355821577/250000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (284997/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 28, 33, 37, 41, 44, 45, 46, 50, 54, 55, 56, 57, 59, 60, 62, 64, 67, 68, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 85, 86, 87, 88] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 118, [23, 0, 48, 31, 11], ⟨236, true, (20149/200000)⟩⟩, ⟨.polynomial 75, [5, 26, 24, 9, 21], ⟨246, true, (53383/250000)⟩⟩, ⟨.polynomial 119, [25, 26, 50, 31, 13], ⟨126, true, (15731/125000)⟩⟩, ⟨.polynomial 120, [23, 41, 0, 55, 26, 30, 17], ⟨46, false, (39851/200000)⟩⟩, ⟨.polynomial 121, [21, 55, 19, 31, 37, 41, 39], ⟨15, true, (134461/500000)⟩⟩, ⟨.polynomial 23, [15, 55, 45, 58, 52, 11, 1], ⟨138, true, (245081/500000)⟩⟩, ⟨.polynomial 122, [3, 36, 29, 34, 20, 56, 26], ⟨28, true, (205727/500000)⟩⟩, ⟨.polynomial 123, [29, 0, 19, 35, 9, 37, 28], ⟨89, true, (35943/62500)⟩⟩]
def state29 : List Endpoint := [⟨89, true, (35943/62500)⟩, ⟨28, true, (205727/500000)⟩, ⟨138, true, (245081/500000)⟩, ⟨15, true, (134461/500000)⟩, ⟨46, false, (39851/200000)⟩, ⟨126, true, (15731/125000)⟩, ⟨246, true, (53383/250000)⟩, ⟨236, true, (20149/200000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 83, [19, 44, 20, 58, 56, 38, 31], ⟨89, false, (318047/500000)⟩⟩, ⟨.polynomial 83, [32, 1, 21, 59, 57, 39, 45], ⟨679, true, (302869/1000000)⟩⟩, ⟨.polynomial 124, [30, 1, 32, 60, 34, 40, 0], ⟨18, false, (8161/15625)⟩⟩, ⟨.polynomial 125, [64, 14, 61, 16, 30, 9, 49], ⟨368, true, (23757/125000)⟩⟩, ⟨.polynomial 126, [7, 60, 51, 13, 63, 61, 25], ⟨59, true, (63157/200000)⟩⟩, ⟨.polynomial 84, [20, 12, 7, 62, 22, 10, 39], ⟨268, true, (211047/1000000)⟩⟩, ⟨.polynomial 127, [57, 62, 46, 63, 56, 0, 30], ⟨589, true, (22061/125000)⟩⟩, ⟨.polynomial 86, [35, 49, 23, 60, 40, 61, 56], ⟨356, false, (72849/250000)⟩⟩]
def state30 : List Endpoint := [⟨356, false, (72849/250000)⟩, ⟨589, true, (22061/125000)⟩, ⟨268, true, (211047/1000000)⟩, ⟨59, true, (63157/200000)⟩, ⟨368, true, (23757/125000)⟩, ⟨18, false, (8161/15625)⟩, ⟨679, true, (302869/1000000)⟩, ⟨89, false, (318047/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨356, false, (72849/250000)⟩, ⟨589, true, (22061/125000)⟩, ⟨59, true, (63157/200000)⟩, ⟨368, true, (23757/125000)⟩, ⟨18, false, (8161/15625)⟩, ⟨89, false, (318047/500000)⟩, ⟨15, true, (134461/500000)⟩, ⟨158, true, (197291/500000)⟩, ⟨58, true, (295193/500000)⟩, ⟨159, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 3, 4, 5, 7, 11, 23, 34, 55, 60, 67, 69] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 128, [4, 0, 7, 12, 8, 10, 3], ⟨15, false, (318829/1000000)⟩⟩, ⟨.polynomial 128, [7, 4, 8, 13, 9, 11, 5], ⟨356, true, (68309/250000)⟩⟩, ⟨.polynomial 129, [11, 14, 13, 0, 4, 12, 1], ⟨369, true, (9947/50000)⟩⟩, ⟨.polynomial 130, [8, 3, 4, 15, 5, 6, 0], ⟨58, false, (68441/125000)⟩⟩]
def state31 : List Endpoint := [⟨58, false, (68441/125000)⟩, ⟨369, true, (9947/50000)⟩, ⟨356, true, (68309/250000)⟩, ⟨15, false, (318829/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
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
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hkept6 := retain_endpoints hstate5 retainChecked6
  have hstate6 := replayWithCorners_sound hs hx hr hkept6 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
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
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  exact false_of_endpoints (index := areaIndex (0,5,8))
    (l := 12) (u := 0) (low := (295193/500000)) (high := (68441/125000))
    hstate31 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : False := by
  have hbox := BoundsRpppmp.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hFQR hHQR
  exact Stage1.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hFQR hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rpppmpmpm
