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

/-! The scalar contradiction of the AB/EF route Rpppmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rpppmpmm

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

def facts : List SFact := [Bracket.fact (2,5,6) true, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,8) true, Bracket.fact (7,9,3) true, Bracket.fact (7,9,2) true, Bracket.fact (1,7,8) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,8) true, Bracket.fact (7,2,5) false, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) false hFQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩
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
  let tb16 := (Bracket.fact (1,7,8) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,8) true) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 5, .central true, .hull 2, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .hull 6, .central true, .hull 2, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 4, .central true, .hull 2, false, false⟩]) ht8 (by rfl)
  let tb21 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,8) true) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,9,2) true) :: tb16
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .hull 3, .central true, .hull 2, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht16 (by rfl)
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
  have hf22 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 5) (V 1) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,6)) (sg := true) ht22 (by decide)) (Bracket.read_sound (b := (4,5,6)) (sg := true) ht22 (by decide))
    apply Bracket.fact_intro (2,5,6) true
    change 0 < sarea (W 2) (W 5) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb23 := (Bracket.fact (2,5,6) true) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  exact ht23

def seeds : List Endpoint := [⟨489, false, (162605945791/250000000000)⟩, ⟨148, false, (140674487293/200000000000)⟩, ⟨458, false, (99665423141/250000000000)⟩, ⟨139, false, (665828189387/1000000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5463177659/11000000000)⟩, ⟨349, false, (20550515423/25000000000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨345, false, (25532069711/50000000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨125, false, (413764206491/500000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (81298053931/125000000000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨48, false, (87667/125000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨37, false, (42676404093123/62750000000000)⟩, ⟨13, false, (81297539141/125000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (25743655491/200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109840076979/250000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (65859105223/500000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (2707253070173/11000000000000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (101370544741/200000000000)⟩, ⟨34, true, (142075128171/500000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRpppmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,8,9) false (162605945791/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((162605945791/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (140674487293/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((140674487293/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (99665423141/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((99665423141/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (665828189387/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((665828189387/1000000000000))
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
    cap_seed hs (2,8,9) true (218993/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((218993/250000))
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
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (81298053931/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((81298053931/125000000000))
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
    cap_seed hs (0,4,8) false (87667/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((87667/125000))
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
    cap_seed hs (0,3,7) true (42676404093123/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((42676404093123/62750000000000))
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
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (25743655491/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-25743655491/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,8,9) true (65859105223/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-65859105223/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (2707253070173/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-2707253070173/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,3,4) true (142075128171/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-142075128171/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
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
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,3,5,6,8⟩
def clause : Clause := [[(1,[345, 468]), (-1,[346, 458]), (-1,[348, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,4,7,8⟩
def clause : Clause := [[(-1,[45, 578]), (1,[57, 458]), (-1,[58, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,2,3,4,8⟩
def clause : Clause := [[(-1,[235, 458]), (-1,[245, 358]), (1,[258, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,2,3,4,9⟩
def clause : Clause := [[(-1,[235, 459]), (1,[245, 359]), (-1,[259, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,2,4,8,9⟩
def clause : Clause := [[(1,[245, 589]), (-1,[258, 459]), (-1,[259, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨5,3,4,7,8⟩
def clause : Clause := [[(-1,[345, 578]), (1,[357, 458]), (-1,[358, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨8,0,3,4,9⟩
def clause : Clause := [[(-1,[38, 489]), (1,[48, 389]), (-1,[89, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 6 3 5 1 8
def clause : Clause := [[(-1,[135, 68]), (-1,[158, 36]), (1,[138, 56]), (-1,[358, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 8 2 4 1 9
def clause : Clause := [[(1,[124, 89]), (-1,[149, 28]), (-1,[129, 48]), (-1,[249, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(-1,[256, 89]), (1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 4 5 7 8 9
def clause : Clause := [[(-1,[578, 249]), (1,[789, 245]), (-1,[589, 247]), (-1,[579, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 9 0 3 4 8
def clause : Clause := [[(1,[34, 289]), (-1,[348, 29]), (-1,[48, 239]), (-1,[38, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (1,[17, 345]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 1 4 5 7 8
def clause : Clause := [[(-1,[457, 138]), (-1,[578, 134]), (-1,[478, 135]), (1,[458, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 6 2 4 1 8
def clause : Clause := [[(-1,[124, 368]), (-1,[148, 236]), (1,[128, 346]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 5 1 0 3 6 8
def clause : Clause := [[(-1,[36, 158]), (-1,[368, 15]), (-1,[68, 135]), (1,[38, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 5 6 0 2 4 8
def clause : Clause := [[(1,[24, 568]), (-1,[248, 56]), (-1,[48, 256]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (-1,[134, 256]), (1,[124, 356]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (1,[489, 257]), (-1,[289, 457]), (-1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 5 8 0 4 7 9
def clause : Clause := [[(-1,[47, 589]), (-1,[479, 58]), (1,[79, 458]), (-1,[49, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 5 8 2 3 4 1
def clause : Clause := [[(-1,[234, 158]), (1,[134, 258]), (-1,[124, 358]), (-1,[123, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 5 8 4 1 6 7
def clause : Clause := [[(-1,[146, 578]), (1,[167, 458]), (-1,[467, 158]), (-1,[147, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 6 8 0 2 4 9
def clause : Clause := [[(1,[24, 689]), (-1,[249, 68]), (-1,[49, 268]), (-1,[29, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 7 8 2 3 4 9
def clause : Clause := [[(-1,[234, 789]), (1,[349, 278]), (-1,[249, 378]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 7 8 2 4 5 9
def clause : Clause := [[(1,[245, 789]), (-1,[459, 278]), (-1,[259, 478]), (-1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 7 8 3 4 5 1
def clause : Clause := [[(1,[345, 178]), (-1,[145, 378]), (-1,[135, 478]), (-1,[134, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C67

namespace C68
def terms : SignedPoly := [((249/1000),[]), (-1,[(3,8,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C68

namespace C69
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C69

namespace C70
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C70

namespace C71
def terms : SignedPoly := earSupportTerms (4,8,3,2,1) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C71

namespace C72
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C72

namespace C73
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C73

namespace C74
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(1,[345, 157]), (-1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 0 6 3 4 8 9
def clause : Clause := [[(-1,[348, 69]), (-1,[489, 36]), (1,[389, 46]), (-1,[349, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 2 1 0 3 4 8
def clause : Clause := [[(1,[34, 128]), (-1,[348, 12]), (-1,[48, 123]), (-1,[38, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 2 6 0 3 7 8
def clause : Clause := [[(1,[37, 268]), (-1,[378, 26]), (-1,[78, 236]), (-1,[38, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 2 6 3 4 5 9
def clause : Clause := [[(-1,[345, 269]), (-1,[459, 236]), (1,[359, 246]), (-1,[349, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 2 9 4 5 1 6
def clause : Clause := [[(-1,[145, 269]), (1,[156, 249]), (-1,[146, 259]), (-1,[456, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 3 1 2 4 5 8
def clause : Clause := [[(-1,[245, 138]), (-1,[458, 123]), (1,[258, 134]), (-1,[248, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 4 1 2 5 6 9
def clause : Clause := [[(-1,[256, 149]), (1,[569, 124]), (-1,[269, 145]), (-1,[259, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 4 9 2 5 7 8
def clause : Clause := [[(1,[257, 489]), (-1,[578, 249]), (-1,[278, 459]), (-1,[258, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 5 7 0 3 4 8
def clause : Clause := [[(-1,[34, 578]), (-1,[348, 57]), (1,[48, 357]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 5 7 2 3 4 8
def clause : Clause := [[(-1,[234, 578]), (-1,[348, 257]), (1,[248, 357]), (-1,[238, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 5 7 2 4 1 8
def clause : Clause := [[(-1,[124, 578]), (1,[148, 257]), (-1,[128, 457]), (-1,[248, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(-1,[134, 578]), (1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 1 6 0 3 4 8
def clause : Clause := [[(1,[34, 168]), (-1,[348, 16]), (-1,[48, 136]), (-1,[38, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 1 6 2 4 5 9
def clause : Clause := [[(-1,[245, 169]), (-1,[459, 126]), (-1,[259, 146]), (1,[249, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 6 9 0 3 4 8
def clause : Clause := [[(1,[34, 689]), (-1,[348, 69]), (-1,[48, 369]), (-1,[38, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (2,4,5,9)
def clause : Clause := [[(-1,[245]), (-1,[259]), (1,[249]), (1,[459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (3,4,5,8)
def clause : Clause := [[(1,[345]), (-1,[358]), (1,[348]), (-1,[458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C120

namespace C121
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨1,0,3,7,9⟩
def clause : Clause := [[(-1,[13, 179]), (1,[17, 139]), (-1,[19, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨1,6,7,8,9⟩
def clause : Clause := [[(1,[167, 189]), (-1,[168, 179]), (-1,[169, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(-1,[37, 457]), (-1,[47, 357]), (1,[57, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(1,[247, 167]), (-1,[127, 467]), (-1,[267, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨7,3,4,5,8⟩
def clause : Clause := [[(-1,[347, 578]), (1,[357, 478]), (-1,[378, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨9,2,3,4,5⟩
def clause : Clause := [[(-1,[239, 459]), (1,[249, 359]), (-1,[259, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 0 1 2 4 5 9
def clause : Clause := [[(-1,[245, 19]), (1,[459, 12]), (-1,[259, 14]), (1,[249, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 2 9 0 4 5 6
def clause : Clause := [[(-1,[45, 269]), (-1,[456, 29]), (1,[56, 249]), (-1,[46, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 3 6 2 1 7 9
def clause : Clause := [[(1,[127, 369]), (-1,[179, 236]), (-1,[279, 136]), (-1,[129, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 4 7 0 3 1 8
def clause : Clause := [[(-1,[13, 478]), (-1,[138, 47]), (1,[18, 347]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 5 7 4 6 8 9
def clause : Clause := [[(-1,[468, 579]), (-1,[689, 457]), (1,[489, 567]), (-1,[469, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 5 9 2 4 1 6
def clause : Clause := [[(1,[124, 569]), (-1,[146, 259]), (-1,[126, 459]), (-1,[246, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (1,[124, 69]), (-1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.affine (0,2,4,1)
def clause : Clause := [[(-1,[24]), (-1,[14]), (1,[12]), (1,[124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.affine (0,3,4,8)
def clause : Clause := [[(1,[34]), (-1,[48]), (-1,[38]), (1,[348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [[(1,[357]), (1,[378]), (-1,[358]), (-1,[578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(1,[137]), (1,[378]), (-1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [[(1,[456]), (-1,[467]), (-1,[457]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.affine (4,5,7,8)
def clause : Clause := [[(-1,[457]), (-1,[478]), (1,[458]), (-1,[578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C147

namespace C148
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C148

namespace C149
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.plucker ⟨2,0,1,7,9⟩
def clause : Clause := [[(-1,[12, 279]), (-1,[27, 129]), (1,[29, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.plucker ⟨4,3,1,6,7⟩
def clause : Clause := [[(-1,[134, 467]), (-1,[346, 147]), (1,[347, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(1,[246, 167]), (-1,[126, 467]), (-1,[267, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(-1,[246, 169]), (1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.plucker ⟨7,2,4,6,9⟩
def clause : Clause := [[(1,[247, 679]), (-1,[267, 479]), (-1,[279, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.plucker ⟨7,2,5,8,9⟩
def clause : Clause := [[(1,[257, 789]), (-1,[278, 579]), (-1,[279, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.plucker ⟨7,3,4,1,6⟩
def clause : Clause := [[(1,[347, 167]), (-1,[137, 467]), (-1,[367, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.plucker ⟨7,3,5,1,8⟩
def clause : Clause := [[(1,[357, 178]), (-1,[137, 578]), (-1,[378, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.six 0 1 2 4 7 9
def clause : Clause := [[(-1,[247, 19]), (-1,[479, 12]), (-1,[279, 14]), (1,[249, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.six 2 6 3 1 7 8
def clause : Clause := [[(1,[137, 268]), (-1,[178, 236]), (-1,[378, 126]), (-1,[138, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.fan (4,5,8) 7
def clause : Clause := [[(1,[458]), (-1,[457]), (-1,[578]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.plucker ⟨2,4,5,1,9⟩
def clause : Clause := [[(-1,[245, 129]), (-1,[124, 259]), (1,[249, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C174

namespace C175
def rel : Relation := Relation.plucker ⟨4,5,1,6,9⟩
def clause : Clause := [[(1,[145, 469]), (-1,[456, 149]), (-1,[459, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C175

namespace C176
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C176

namespace C177
def rel : Relation := Relation.plucker ⟨6,2,4,7,9⟩
def clause : Clause := [[(1,[246, 679]), (-1,[267, 469]), (-1,[269, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C177

namespace C178
def rel : Relation := Relation.plucker ⟨6,2,1,7,9⟩
def clause : Clause := [[(1,[126, 679]), (-1,[267, 169]), (-1,[269, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C178

namespace C179
def rel : Relation := Relation.plucker ⟨6,4,1,8,9⟩
def clause : Clause := [[(1,[146, 689]), (-1,[468, 169]), (-1,[469, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C179

namespace C180
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(-1,[27, 147]), (-1,[47, 127]), (1,[17, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C180

namespace C181
def rel : Relation := Relation.plucker ⟨7,0,2,1,9⟩
def clause : Clause := [[(-1,[27, 179]), (-1,[17, 279]), (1,[79, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C181

namespace C182
def rel : Relation := Relation.plucker ⟨7,2,3,8,9⟩
def clause : Clause := [[(-1,[237, 789]), (1,[278, 379]), (-1,[279, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C182

namespace C183
def rel : Relation := Relation.plucker ⟨7,2,5,1,8⟩
def clause : Clause := [[(1,[257, 178]), (-1,[127, 578]), (-1,[278, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C183

namespace C184
def rel : Relation := Relation.plucker ⟨7,2,5,1,9⟩
def clause : Clause := [[(-1,[257, 179]), (-1,[127, 579]), (1,[279, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C184

namespace C185
def rel : Relation := Relation.plucker ⟨7,3,6,8,9⟩
def clause : Clause := [[(-1,[367, 789]), (-1,[378, 679]), (1,[379, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C185

namespace C186
def rel : Relation := Relation.plucker ⟨7,4,6,8,9⟩
def clause : Clause := [[(-1,[467, 789]), (1,[478, 679]), (-1,[479, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C186

namespace C187
def rel : Relation := Relation.plucker ⟨9,2,5,7,8⟩
def clause : Clause := [[(-1,[259, 789]), (1,[279, 589]), (-1,[289, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C187

namespace C188
def rel : Relation := Relation.plucker ⟨9,2,6,7,8⟩
def clause : Clause := [[(-1,[269, 789]), (-1,[279, 689]), (1,[289, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C188

namespace C189
def rel : Relation := Relation.plucker ⟨9,1,6,7,8⟩
def clause : Clause := [[(-1,[169, 789]), (-1,[179, 689]), (1,[189, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C189

namespace C190
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [[(-1,[126, 47]), (1,[167, 24]), (-1,[267, 14]), (-1,[127, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C190

namespace C191
def rel : Relation := Relation.six 0 4 2 1 7 9
def clause : Clause := [[(1,[127, 49]), (-1,[179, 24]), (-1,[279, 14]), (-1,[129, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C191

namespace C192
def rel : Relation := Relation.six 0 4 2 6 7 9
def clause : Clause := [[(-1,[267, 49]), (1,[679, 24]), (-1,[279, 46]), (-1,[269, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C192

namespace C193
def rel : Relation := Relation.six 0 1 2 4 6 9
def clause : Clause := [[(-1,[246, 19]), (-1,[469, 12]), (-1,[269, 14]), (1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C193

namespace C194
def rel : Relation := Relation.six 0 6 2 5 7 9
def clause : Clause := [[(-1,[257, 69]), (-1,[579, 26]), (1,[279, 56]), (-1,[259, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C194

namespace C195
def rel : Relation := Relation.six 0 6 2 1 7 8
def clause : Clause := [[(-1,[127, 68]), (-1,[178, 26]), (-1,[278, 16]), (1,[128, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C195

namespace C196
def rel : Relation := Relation.six 0 6 2 1 7 9
def clause : Clause := [[(1,[127, 69]), (-1,[179, 26]), (-1,[279, 16]), (-1,[129, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C196

namespace C197
def rel : Relation := Relation.six 0 6 3 1 7 8
def clause : Clause := [[(-1,[137, 68]), (-1,[178, 36]), (-1,[378, 16]), (1,[138, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C197

namespace C198
def rel : Relation := Relation.six 2 4 5 1 8 9
def clause : Clause := [[(1,[158, 249]), (-1,[189, 245]), (-1,[589, 124]), (-1,[159, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C198

namespace C199
def rel : Relation := Relation.six 2 5 0 6 7 9
def clause : Clause := [[(-1,[67, 259]), (1,[679, 25]), (-1,[79, 256]), (-1,[69, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C199

namespace C200
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C200

namespace C201
def rel : Relation := Relation.six 2 5 4 1 6 9
def clause : Clause := [[(-1,[146, 259]), (-1,[169, 245]), (1,[469, 125]), (-1,[149, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C201

namespace C202
def rel : Relation := Relation.six 2 5 4 6 7 9
def clause : Clause := [[(-1,[467, 259]), (1,[679, 245]), (-1,[479, 256]), (-1,[469, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C202

namespace C203
def rel : Relation := Relation.six 2 1 4 5 7 8
def clause : Clause := [[(-1,[457, 128]), (-1,[578, 124]), (-1,[478, 125]), (1,[458, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C203

namespace C204
def rel : Relation := Relation.six 2 6 3 5 1 8
def clause : Clause := [[(1,[135, 268]), (-1,[158, 236]), (-1,[138, 256]), (-1,[358, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C204

namespace C205
def rel : Relation := Relation.six 2 6 4 5 7 8
def clause : Clause := [[(-1,[457, 268]), (-1,[578, 246]), (-1,[478, 256]), (1,[458, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C205

namespace C206
def rel : Relation := Relation.six 2 6 5 7 8 9
def clause : Clause := [[(-1,[578, 269]), (-1,[789, 256]), (1,[589, 267]), (-1,[579, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C206

namespace C207
def rel : Relation := Relation.six 2 7 3 4 5 8
def clause : Clause := [[(1,[345, 278]), (-1,[458, 237]), (-1,[358, 247]), (-1,[348, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C207

namespace C208
def rel : Relation := Relation.six 2 7 3 1 6 9
def clause : Clause := [[(-1,[136, 279]), (-1,[169, 237]), (1,[369, 127]), (-1,[139, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C208

namespace C209
def rel : Relation := Relation.six 2 7 5 1 8 9
def clause : Clause := [[(1,[158, 279]), (-1,[189, 257]), (-1,[589, 127]), (-1,[159, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C209

namespace C210
def rel : Relation := Relation.six 2 9 3 5 1 8
def clause : Clause := [[(1,[135, 289]), (-1,[158, 239]), (-1,[138, 259]), (-1,[358, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C210

namespace C211
def rel : Relation := Relation.six 2 9 4 5 1 7
def clause : Clause := [[(-1,[145, 279]), (1,[157, 249]), (-1,[147, 259]), (-1,[457, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C211

namespace C212
def rel : Relation := Relation.six 3 4 2 1 6 7
def clause : Clause := [[(-1,[126, 347]), (-1,[167, 234]), (-1,[267, 134]), (1,[127, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C212

namespace C213
def rel : Relation := Relation.six 3 7 2 5 8 9
def clause : Clause := [[(1,[258, 379]), (-1,[589, 237]), (-1,[289, 357]), (-1,[259, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C213

namespace C214
def rel : Relation := Relation.six 3 8 2 4 1 6
def clause : Clause := [[(1,[124, 368]), (-1,[146, 238]), (-1,[126, 348]), (-1,[246, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C214

namespace C215
def rel : Relation := Relation.six 3 8 2 4 1 7
def clause : Clause := [[(1,[124, 378]), (-1,[147, 238]), (-1,[127, 348]), (-1,[247, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C215

namespace C216
def rel : Relation := Relation.six 4 1 2 5 6 8
def clause : Clause := [[(-1,[256, 148]), (1,[568, 124]), (-1,[268, 145]), (-1,[258, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C216

namespace C217
def rel : Relation := Relation.six 4 7 0 3 6 8
def clause : Clause := [[(-1,[36, 478]), (-1,[368, 47]), (-1,[68, 347]), (1,[38, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C217

namespace C218
def rel : Relation := Relation.six 4 9 5 6 7 8
def clause : Clause := [[(1,[567, 489]), (-1,[678, 459]), (-1,[578, 469]), (-1,[568, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C218

namespace C219
def rel : Relation := Relation.six 5 7 3 4 6 8
def clause : Clause := [[(-1,[346, 578]), (1,[468, 357]), (-1,[368, 457]), (-1,[348, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C219

namespace C220
def rel : Relation := Relation.six 6 9 2 3 4 7
def clause : Clause := [[(-1,[234, 679]), (-1,[347, 269]), (-1,[247, 369]), (1,[237, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C220

namespace C221
def rel : Relation := Relation.six 6 9 2 3 4 8
def clause : Clause := [[(1,[234, 689]), (-1,[348, 269]), (-1,[248, 369]), (-1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C221

namespace C222
def rel : Relation := Relation.six 6 9 2 3 5 7
def clause : Clause := [[(1,[235, 679]), (-1,[357, 269]), (-1,[257, 369]), (-1,[237, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C222

namespace C223
def rel : Relation := Relation.six 7 8 2 3 4 5
def clause : Clause := [[(-1,[234, 578]), (1,[345, 278]), (-1,[245, 378]), (-1,[235, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C223

namespace C224
def rel : Relation := Relation.six 7 9 0 2 6 8
def clause : Clause := [[(-1,[26, 789]), (-1,[268, 79]), (-1,[68, 279]), (1,[28, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C224

namespace C225
def rel : Relation := Relation.six 7 9 4 1 6 8
def clause : Clause := [[(-1,[146, 789]), (-1,[168, 479]), (-1,[468, 179]), (1,[148, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C225

namespace C226
def rel : Relation := Relation.affine (0,2,4,8)
def clause : Clause := [[(1,[24]), (-1,[48]), (-1,[28]), (1,[248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C226

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause, C176.clause, C177.clause, C178.clause, C179.clause, C180.clause, C181.clause, C182.clause, C183.clause, C184.clause, C185.clause, C186.clause, C187.clause, C188.clause, C189.clause, C190.clause, C191.clause, C192.clause, C193.clause, C194.clause, C195.clause, C196.clause, C197.clause, C198.clause, C199.clause, C200.clause, C201.clause, C202.clause, C203.clause, C204.clause, C205.clause, C206.clause, C207.clause, C208.clause, C209.clause, C210.clause, C211.clause, C212.clause, C213.clause, C214.clause, C215.clause, C216.clause, C217.clause, C218.clause, C219.clause, C220.clause, C221.clause, C222.clause, C223.clause, C224.clause, C225.clause, C226.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C67.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C67.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C68.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 2) (by decide) hO
      change sarea (W 3) (W 8) (W 4) < 249/1000 at hcap
      norm_num [C68.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C69.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C69.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C70.terms (by
      have hO := p.occupied_ear 3 1 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C70.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 4 8 3 2 1 false (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C72.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C72.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C73.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 9) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C73.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C148.terms (by
      have h := p.upper_area.2
      norm_num [C148.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel false (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel false (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel false (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel false (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel true (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel true (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel true (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel false (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel true (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel true (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel true (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel false (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel true (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel false (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel true (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel true (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel true (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel true (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel true (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel true (by decide) (by decide +kernel)),
    (by rw [← C175.index_eq]; exact equation_clause hs C175.rel false (by decide) (by decide +kernel)),
    (by rw [← C176.index_eq]; exact equation_clause hs C176.rel false (by decide) (by decide +kernel)),
    (by rw [← C177.index_eq]; exact equation_clause hs C177.rel true (by decide) (by decide +kernel)),
    (by rw [← C178.index_eq]; exact equation_clause hs C178.rel false (by decide) (by decide +kernel)),
    (by rw [← C179.index_eq]; exact equation_clause hs C179.rel true (by decide) (by decide +kernel)),
    (by rw [← C180.index_eq]; exact equation_clause hs C180.rel false (by decide) (by decide +kernel)),
    (by rw [← C181.index_eq]; exact equation_clause hs C181.rel true (by decide) (by decide +kernel)),
    (by rw [← C182.index_eq]; exact equation_clause hs C182.rel true (by decide) (by decide +kernel)),
    (by rw [← C183.index_eq]; exact equation_clause hs C183.rel false (by decide) (by decide +kernel)),
    (by rw [← C184.index_eq]; exact equation_clause hs C184.rel false (by decide) (by decide +kernel)),
    (by rw [← C185.index_eq]; exact equation_clause hs C185.rel false (by decide) (by decide +kernel)),
    (by rw [← C186.index_eq]; exact equation_clause hs C186.rel false (by decide) (by decide +kernel)),
    (by rw [← C187.index_eq]; exact equation_clause hs C187.rel true (by decide) (by decide +kernel)),
    (by rw [← C188.index_eq]; exact equation_clause hs C188.rel true (by decide) (by decide +kernel)),
    (by rw [← C189.index_eq]; exact equation_clause hs C189.rel true (by decide) (by decide +kernel)),
    (by rw [← C190.index_eq]; exact equation_clause hs C190.rel true (by decide) (by decide +kernel)),
    (by rw [← C191.index_eq]; exact equation_clause hs C191.rel false (by decide) (by decide +kernel)),
    (by rw [← C192.index_eq]; exact equation_clause hs C192.rel true (by decide) (by decide +kernel)),
    (by rw [← C193.index_eq]; exact equation_clause hs C193.rel true (by decide) (by decide +kernel)),
    (by rw [← C194.index_eq]; exact equation_clause hs C194.rel true (by decide) (by decide +kernel)),
    (by rw [← C195.index_eq]; exact equation_clause hs C195.rel true (by decide) (by decide +kernel)),
    (by rw [← C196.index_eq]; exact equation_clause hs C196.rel false (by decide) (by decide +kernel)),
    (by rw [← C197.index_eq]; exact equation_clause hs C197.rel true (by decide) (by decide +kernel)),
    (by rw [← C198.index_eq]; exact equation_clause hs C198.rel true (by decide) (by decide +kernel)),
    (by rw [← C199.index_eq]; exact equation_clause hs C199.rel false (by decide) (by decide +kernel)),
    (by rw [← C200.index_eq]; exact equation_clause hs C200.rel true (by decide) (by decide +kernel)),
    (by rw [← C201.index_eq]; exact equation_clause hs C201.rel false (by decide) (by decide +kernel)),
    (by rw [← C202.index_eq]; exact equation_clause hs C202.rel true (by decide) (by decide +kernel)),
    (by rw [← C203.index_eq]; exact equation_clause hs C203.rel true (by decide) (by decide +kernel)),
    (by rw [← C204.index_eq]; exact equation_clause hs C204.rel false (by decide) (by decide +kernel)),
    (by rw [← C205.index_eq]; exact equation_clause hs C205.rel true (by decide) (by decide +kernel)),
    (by rw [← C206.index_eq]; exact equation_clause hs C206.rel true (by decide) (by decide +kernel)),
    (by rw [← C207.index_eq]; exact equation_clause hs C207.rel false (by decide) (by decide +kernel)),
    (by rw [← C208.index_eq]; exact equation_clause hs C208.rel false (by decide) (by decide +kernel)),
    (by rw [← C209.index_eq]; exact equation_clause hs C209.rel true (by decide) (by decide +kernel)),
    (by rw [← C210.index_eq]; exact equation_clause hs C210.rel false (by decide) (by decide +kernel)),
    (by rw [← C211.index_eq]; exact equation_clause hs C211.rel true (by decide) (by decide +kernel)),
    (by rw [← C212.index_eq]; exact equation_clause hs C212.rel true (by decide) (by decide +kernel)),
    (by rw [← C213.index_eq]; exact equation_clause hs C213.rel false (by decide) (by decide +kernel)),
    (by rw [← C214.index_eq]; exact equation_clause hs C214.rel true (by decide) (by decide +kernel)),
    (by rw [← C215.index_eq]; exact equation_clause hs C215.rel true (by decide) (by decide +kernel)),
    (by rw [← C216.index_eq]; exact equation_clause hs C216.rel false (by decide) (by decide +kernel)),
    (by rw [← C217.index_eq]; exact equation_clause hs C217.rel false (by decide) (by decide +kernel)),
    (by rw [← C218.index_eq]; exact equation_clause hs C218.rel true (by decide) (by decide +kernel)),
    (by rw [← C219.index_eq]; exact equation_clause hs C219.rel true (by decide) (by decide +kernel)),
    (by rw [← C220.index_eq]; exact equation_clause hs C220.rel true (by decide) (by decide +kernel)),
    (by rw [← C221.index_eq]; exact equation_clause hs C221.rel false (by decide) (by decide +kernel)),
    (by rw [← C222.index_eq]; exact equation_clause hs C222.rel false (by decide) (by decide +kernel)),
    (by rw [← C223.index_eq]; exact equation_clause hs C223.rel true (by decide) (by decide +kernel)),
    (by rw [← C224.index_eq]; exact equation_clause hs C224.rel false (by decide) (by decide +kernel)),
    (by rw [← C225.index_eq]; exact equation_clause hs C225.rel false (by decide) (by decide +kernel)),
    (by rw [← C226.index_eq]; exact equation_clause hs C226.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [20, 75, 40], ⟨17, false, (281897/500000)⟩⟩, ⟨.polynomial 1, [82, 71, 80, 74, 23], ⟨56, true, (24749/200000)⟩⟩, ⟨.polynomial 2, [88, 59, 87, 63, 16], ⟨29, true, (51769/500000)⟩⟩, ⟨.polynomial 3, [71, 65, 69, 66, 13], ⟨234, true, (108011/1000000)⟩⟩, ⟨.polynomial 4, [68, 58, 65, 64, 15], ⟨246, true, (4869/40000)⟩⟩, ⟨.polynomial 5, [86, 56, 83, 58, 31], ⟨358, true, (76297/500000)⟩⟩, ⟨.polynomial 6, [88, 55, 85, 58, 30], ⟨346, true, (103457/1000000)⟩⟩, ⟨.polynomial 7, [87, 1, 85, 57, 32], ⟨138, true, (103183/500000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (103183/500000)⟩, ⟨346, true, (103457/1000000)⟩, ⟨358, true, (76297/500000)⟩, ⟨246, true, (4869/40000)⟩, ⟨234, true, (108011/1000000)⟩, ⟨29, true, (51769/500000)⟩, ⟨56, true, (24749/200000)⟩, ⟨17, false, (281897/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [4, 58, 76, 61, 15], ⟨235, true, (75011/500000)⟩⟩, ⟨.polynomial 9, [95, 49, 84, 72, 29], ⟨247, true, (24137/200000)⟩⟩, ⟨.polynomial 10, [6, 45, 71, 61, 16], ⟨248, true, (14397/125000)⟩⟩, ⟨.polynomial 11, [74, 54, 0, 57, 26], ⟨148, true, (302103/1000000)⟩⟩, ⟨.polynomial 12, [1, 54, 73, 55, 12], ⟨245, true, (3927/12500)⟩⟩, ⟨.polynomial 12, [2, 55, 74, 56, 28], ⟨489, true, (296141/1000000)⟩⟩, ⟨.polynomial 13, [7, 57, 65, 59, 22], ⟨468, true, (53669/500000)⟩⟩, ⟨.polynomial 14, [96, 58, 92, 9, 23], ⟨58, true, (360303/1000000)⟩⟩]
def state1 : List Endpoint := [⟨58, true, (360303/1000000)⟩, ⟨468, true, (53669/500000)⟩, ⟨489, true, (296141/1000000)⟩, ⟨245, true, (3927/12500)⟩, ⟨148, true, (302103/1000000)⟩, ⟨248, true, (14397/125000)⟩, ⟨247, true, (24137/200000)⟩, ⟨235, true, (75011/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [93, 49, 0, 60, 18], ⟨57, true, (9321/62500)⟩⟩, ⟨.polynomial 16, [8, 60, 4, 11, 25], ⟨258, true, (175847/1000000)⟩⟩, ⟨.polynomial 17, [9, 60, 77, 71, 33], ⟨359, true, (133033/1000000)⟩⟩, ⟨.polynomial 18, [1, 61, 78, 62, 34], ⟨589, true, (68257/500000)⟩⟩, ⟨.polynomial 19, [70, 63, 14, 66, 28], ⟨158, true, (7641/25000)⟩⟩, ⟨.polynomial 20, [74, 54, 15, 65, 23], ⟨357, true, (50341/500000)⟩⟩, ⟨.polynomial 21, [107, 61, 93, 85, 42], ⟨129, true, (48807/500000)⟩⟩, ⟨.polynomial 22, [103, 11, 99, 15, 30], ⟨18, true, (162887/1000000)⟩⟩]
def state2 : List Endpoint := [⟨18, true, (162887/1000000)⟩, ⟨129, true, (48807/500000)⟩, ⟨357, true, (50341/500000)⟩, ⟨158, true, (7641/25000)⟩, ⟨589, true, (68257/500000)⟩, ⟨359, true, (133033/1000000)⟩, ⟨258, true, (175847/1000000)⟩, ⟨57, true, (9321/62500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [104, 58, 95, 74, 27], ⟨15, true, (10727/100000)⟩⟩, ⟨.polynomial 23, [105, 59, 96, 75, 43], ⟨139, true, (54909/500000)⟩⟩, ⟨.polynomial 24, [104, 69, 10, 77, 31], ⟨48, true, (224199/1000000)⟩⟩, ⟨.polynomial 24, [105, 70, 11, 78, 46], ⟨358, true, (158767/1000000)⟩⟩, ⟨.polynomial 25, [106, 14, 97, 79, 47], ⟨389, true, (67637/500000)⟩⟩, ⟨.polynomial 26, [90, 63, 6, 71, 40], ⟨149, true, (99033/1000000)⟩⟩, ⟨.polynomial 27, [83, 100, 73, 109, 81, 28, 35], ⟨46, true, (127659/1000000)⟩⟩, ⟨.polynomial 28, [81, 101, 10, 110, 3, 103, 35], ⟨56, true, (64251/500000)⟩⟩]
def state3 : List Endpoint := [⟨56, true, (64251/500000)⟩, ⟨46, true, (127659/1000000)⟩, ⟨149, true, (99033/1000000)⟩, ⟨389, true, (67637/500000)⟩, ⟨358, true, (158767/1000000)⟩, ⟨48, true, (224199/1000000)⟩, ⟨139, true, (54909/500000)⟩, ⟨15, true, (10727/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 29, [2, 115, 9, 5, 93, 8, 46], ⟨89, true, (93/500)⟩⟩, ⟨.polynomial 30, [93, 0, 87, 17, 92, 103, 60], ⟨569, true, (141461/1000000)⟩⟩, ⟨.polynomial 31, [83, 95, 65, 30, 8, 29, 48], ⟨369, true, (50319/500000)⟩⟩, ⟨.polynomial 32, [68, 96, 15, 25, 67, 24, 50], ⟨789, true, (132939/1000000)⟩⟩, ⟨.polynomial 33, [87, 33, 9, 101, 114, 97, 62], ⟨289, true, (16227/50000)⟩⟩, ⟨.polynomial 34, [113, 15, 77, 118, 112, 87, 45], ⟨17, true, (118189/500000)⟩⟩, ⟨.polynomial 35, [82, 30, 71, 90, 75, 88, 40], ⟨137, true, (264709/1000000)⟩⟩, ⟨.polynomial 36, [102, 87, 27, 106, 28, 88, 49], ⟨346, true, (123361/1000000)⟩⟩]
def state4 : List Endpoint := [⟨346, true, (123361/1000000)⟩, ⟨137, true, (264709/1000000)⟩, ⟨17, true, (118189/500000)⟩, ⟨289, true, (16227/50000)⟩, ⟨789, true, (132939/1000000)⟩, ⟨369, true, (50319/500000)⟩, ⟨569, true, (141461/1000000)⟩, ⟨89, true, (93/500)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 37, [121, 77, 12, 115, 118, 84, 57], ⟨347, true, (20547/200000)⟩⟩, ⟨.polynomial 38, [120, 20, 89, 16, 111, 91, 63], ⟨156, true, (148223/1000000)⟩⟩, ⟨.polynomial 39, [31, 10, 15, 102, 125, 87, 71], ⟨568, true, (514/3125)⟩⟩, ⟨.polynomial 40, [39, 1, 95, 103, 111, 88, 57], ⟨356, true, (154137/1000000)⟩⟩, ⟨.polynomial 41, [33, 76, 7, 88, 105, 77, 44], ⟨257, true, (81051/500000)⟩⟩, ⟨.polynomial 42, [120, 25, 81, 29, 119, 78, 47], ⟨79, true, (90491/500000)⟩⟩, ⟨.polynomial 43, [42, 25, 109, 18, 114, 89, 53], ⟨258, true, (253797/1000000)⟩⟩, ⟨.polynomial 44, [88, 80, 85, 26, 87, 4, 49], ⟨167, true, (34951/200000)⟩⟩]
def state5 : List Endpoint := [⟨167, true, (34951/200000)⟩, ⟨258, true, (253797/1000000)⟩, ⟨79, true, (90491/500000)⟩, ⟨257, true, (81051/500000)⟩, ⟨356, true, (154137/1000000)⟩, ⟨568, true, (514/3125)⟩, ⟨156, true, (148223/1000000)⟩, ⟨347, true, (20547/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨167, true, (34951/200000)⟩, ⟨258, true, (253797/1000000)⟩, ⟨79, true, (90491/500000)⟩, ⟨257, true, (81051/500000)⟩, ⟨356, true, (154137/1000000)⟩, ⟨347, true, (20547/200000)⟩, ⟨346, true, (123361/1000000)⟩, ⟨137, true, (264709/1000000)⟩, ⟨17, true, (118189/500000)⟩, ⟨789, true, (132939/1000000)⟩, ⟨369, true, (50319/500000)⟩, ⟨569, true, (141461/1000000)⟩, ⟨56, true, (64251/500000)⟩, ⟨46, true, (127659/1000000)⟩, ⟨149, true, (99033/1000000)⟩, ⟨389, true, (67637/500000)⟩, ⟨358, true, (158767/1000000)⟩, ⟨139, true, (54909/500000)⟩, ⟨129, true, (48807/500000)⟩, ⟨357, true, (50341/500000)⟩, ⟨158, true, (7641/25000)⟩, ⟨359, true, (133033/1000000)⟩, ⟨57, true, (9321/62500)⟩, ⟨58, true, (360303/1000000)⟩, ⟨468, true, (53669/500000)⟩, ⟨248, true, (14397/125000)⟩, ⟨247, true, (24137/200000)⟩, ⟨138, true, (103183/500000)⟩, ⟨246, true, (4869/40000)⟩, ⟨234, true, (108011/1000000)⟩, ⟨29, true, (51769/500000)⟩, ⟨17, false, (281897/500000)⟩, ⟨489, false, (162605945791/250000000000)⟩, ⟨148, false, (140674487293/200000000000)⟩, ⟨458, false, (99665423141/250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (20550515423/25000000000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨345, false, (25532069711/50000000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨125, false, (413764206491/500000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (81298053931/125000000000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨48, false, (87667/125000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨37, false, (42676404093123/62750000000000)⟩, ⟨13, false, (81297539141/125000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25743655491/200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109840076979/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (101370544741/200000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 22, 25, 26, 27, 29, 31, 32, 33, 37, 38, 40, 43, 44, 45, 47, 48, 49, 50, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 84, 85, 88, 90, 91, 92, 94, 95, 97, 98, 99, 100, 102, 103, 104, 106, 107, 108, 109, 111, 113, 114, 115, 116, 118, 119, 120, 122, 123, 124, 126, 127, 129, 131, 132, 133] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 45, [83, 88, 93, 77, 99, 24, 59], ⟨168, true, (14561/100000)⟩⟩, ⟨.polynomial 46, [83, 89, 92, 78, 31, 25, 60], ⟨689, true, (589/4000)⟩⟩, ⟨.polynomial 47, [31, 11, 84, 73, 86, 67, 38], ⟨278, true, (31887/250000)⟩⟩, ⟨.polynomial 48, [70, 0, 83, 68, 85, 65, 48], ⟨789, true, (74167/500000)⟩⟩, ⟨.polynomial 49, [74, 75, 77, 69, 79, 66, 42], ⟨178, true, (192519/1000000)⟩⟩, ⟨.polynomial 50, [101, 1, 21, 7, 99, 66, 52], ⟨379, true, (151869/1000000)⟩⟩, ⟨.polynomial 51, [104, 19, 34], ⟨24, true, (21399/62500)⟩⟩, ⟨.polynomial 52, [102, 20, 13], ⟨34, true, (17201/50000)⟩⟩]
def state6 : List Endpoint := [⟨34, true, (17201/50000)⟩, ⟨24, true, (21399/62500)⟩, ⟨379, true, (151869/1000000)⟩, ⟨178, true, (192519/1000000)⟩, ⟨789, true, (74167/500000)⟩, ⟨278, true, (31887/250000)⟩, ⟨689, true, (589/4000)⟩, ⟨168, true, (14561/100000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 53, [100, 30, 77], ⟨45, true, (10473/31250)⟩⟩, ⟨.polynomial 54, [101, 17, 75], ⟨14, true, (211189/500000)⟩⟩, ⟨.polynomial 55, [102, 12, 74], ⟨49, true, (183491/500000)⟩⟩, ⟨.polynomial 56, [97, 87, 21], ⟨239, true, (143319/500000)⟩⟩, ⟨.polynomial 57, [38, 15, 81], ⟨245, true, (375787/1000000)⟩⟩, ⟨.polynomial 58, [94, 89, 24], ⟨259, true, (327461/1000000)⟩⟩, ⟨.polynomial 59, [93, 92, 14], ⟨127, true, (72151/200000)⟩⟩, ⟨.polynomial 60, [94, 92, 14], ⟨128, true, (33161/100000)⟩⟩]
def state7 : List Endpoint := [⟨128, true, (33161/100000)⟩, ⟨127, true, (72151/200000)⟩, ⟨259, true, (327461/1000000)⟩, ⟨245, true, (375787/1000000)⟩, ⟨239, true, (143319/500000)⟩, ⟨49, true, (183491/500000)⟩, ⟨14, true, (211189/500000)⟩, ⟨45, true, (10473/31250)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 61, [21, 35, 85], ⟨345, true, (296417/1000000)⟩⟩, ⟨.polynomial 62, [22, 24, 83], ⟨134, true, (115111/250000)⟩⟩, ⟨.polynomial 63, [23, 12, 82], ⟨349, true, (86901/250000)⟩⟩, ⟨.polynomial 64, [85, 84, 14], ⟨148, true, (378519/1000000)⟩⟩, ⟨.polynomial 65, [85, 84, 16], ⟨489, true, (167167/500000)⟩⟩, ⟨.polynomial 66, [11, 72], ⟨15, true, (137489/1000000)⟩⟩, ⟨.polynomial 67, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 68, [], ⟨348, false, (249/1000)⟩⟩]
def state8 : List Endpoint := [⟨348, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨15, true, (137489/1000000)⟩, ⟨489, true, (167167/500000)⟩, ⟨148, true, (378519/1000000)⟩, ⟨349, true, (86901/250000)⟩, ⟨134, true, (115111/250000)⟩, ⟨345, true, (296417/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 69, [], ⟨459, false, (249/1000)⟩⟩, ⟨.polynomial 70, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [84, 107, 38, 124, 18, 55, 9], ⟨346, true, (82607/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [85, 108, 39, 125, 121, 112, 43], ⟨368, true, (126933/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [85, 105, 116, 126, 19, 15, 96], ⟨456, true, (305211/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [86, 106, 117, 127, 19, 112, 9], ⟨146, true, (440111/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [87, 107, 118, 128, 122, 56, 95], ⟨467, true, (19549/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [88, 108, 119, 129, 20, 113, 10], ⟨469, true, (200789/500000)⟩⟩]
def state9 : List Endpoint := [⟨469, true, (200789/500000)⟩, ⟨467, true, (19549/200000)⟩, ⟨146, true, (440111/1000000)⟩, ⟨456, true, (305211/1000000)⟩, ⟨368, true, (126933/1000000)⟩, ⟨346, true, (82607/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [89, 109, 120, 130, 40, 17, 27], ⟨167, true, (228873/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [89, 6, 46, 128, 122, 50, 47], ⟨169, true, (48153/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,2, true⟩, [88, 106, 124, 129, 11, 8], ⟨26, false, (42679/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [89, 107, 125, 130, 58, 51, 55], ⟨568, true, (208587/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [88, 8, 124, 131, 132, 59], ⟨56, true, (142511/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [89, 9, 125, 132, 15, 110, 57], ⟨156, true, (55723/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [88, 104, 46, 130, 97, 12], ⟨27, false, (274859/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [89, 105, 47, 131, 32, 122], ⟨247, true, (64273/500000)⟩⟩]
def state10 : List Endpoint := [⟨247, true, (64273/500000)⟩, ⟨27, false, (274859/500000)⟩, ⟨156, true, (55723/250000)⟩, ⟨56, true, (142511/1000000)⟩, ⟨568, true, (208587/1000000)⟩, ⟨26, false, (42679/200000)⟩, ⟨169, true, (48153/500000)⟩, ⟨167, true, (228873/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨247, true, (64273/500000)⟩, ⟨27, false, (274859/500000)⟩, ⟨156, true, (55723/250000)⟩, ⟨56, true, (142511/1000000)⟩, ⟨568, true, (208587/1000000)⟩, ⟨26, false, (42679/200000)⟩, ⟨169, true, (48153/500000)⟩, ⟨167, true, (228873/1000000)⟩, ⟨469, true, (200789/500000)⟩, ⟨467, true, (19549/200000)⟩, ⟨146, true, (440111/1000000)⟩, ⟨456, true, (305211/1000000)⟩, ⟨368, true, (126933/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨489, true, (167167/500000)⟩, ⟨148, true, (378519/1000000)⟩, ⟨349, true, (86901/250000)⟩, ⟨134, true, (115111/250000)⟩, ⟨345, true, (296417/1000000)⟩, ⟨128, true, (33161/100000)⟩, ⟨127, true, (72151/200000)⟩, ⟨259, true, (327461/1000000)⟩, ⟨245, true, (375787/1000000)⟩, ⟨239, true, (143319/500000)⟩, ⟨14, true, (211189/500000)⟩, ⟨45, true, (10473/31250)⟩, ⟨689, true, (589/4000)⟩, ⟨168, true, (14561/100000)⟩, ⟨258, true, (253797/1000000)⟩, ⟨257, true, (81051/500000)⟩, ⟨356, true, (154137/1000000)⟩, ⟨347, true, (20547/200000)⟩, ⟨17, true, (118189/500000)⟩, ⟨46, true, (127659/1000000)⟩, ⟨149, true, (99033/1000000)⟩, ⟨389, true, (67637/500000)⟩, ⟨358, true, (158767/1000000)⟩, ⟨139, true, (54909/500000)⟩, ⟨129, true, (48807/500000)⟩, ⟨357, true, (50341/500000)⟩, ⟨359, true, (133033/1000000)⟩, ⟨58, true, (360303/1000000)⟩, ⟨248, true, (14397/125000)⟩, ⟨138, true, (103183/500000)⟩, ⟨246, true, (4869/40000)⟩, ⟨234, true, (108011/1000000)⟩, ⟨29, true, (51769/500000)⟩, ⟨17, false, (281897/500000)⟩, ⟨489, false, (162605945791/250000000000)⟩, ⟨148, false, (140674487293/200000000000)⟩, ⟨458, false, (99665423141/250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (20550515423/25000000000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨345, false, (25532069711/50000000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨125, false, (413764206491/500000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (81298053931/125000000000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨48, false, (87667/125000)⟩, ⟨14, false, (374897/500000)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨37, false, (42676404093123/62750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25743655491/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (101370544741/200000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 38, 39, 41, 43, 44, 45, 48, 53, 54, 55, 56, 57, 58, 59, 61, 63, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 116, 117, 118, 119, 121, 122, 125, 126, 127, 128, 129, 132, 134, 135, 136, 137, 138, 139] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [68, 81, 34, 100, 106, 62], ⟨127, false, (64563/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [69, 82, 35, 101, 105, 45, 22], ⟨278, true, (8117/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [70, 83, 36, 102, 50, 63, 42], ⟨279, false, (316861/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [71, 84, 37, 103, 104, 91, 48], ⟨378, true, (130131/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [66, 14, 96, 50, 66], ⟨246, false, (170429/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [67, 15, 97, 51, 28, 87, 83], ⟨569, true, (211069/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [68, 87, 28, 6, 29, 88, 84], ⟨579, true, (117949/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [68, 15, 96, 53, 113, 33, 106], ⟨16, true, (127969/1000000)⟩⟩]
def state11 : List Endpoint := [⟨16, true, (127969/1000000)⟩, ⟨579, true, (117949/1000000)⟩, ⟨569, true, (211069/1000000)⟩, ⟨246, false, (170429/500000)⟩, ⟨378, true, (130131/1000000)⟩, ⟨279, false, (316861/500000)⟩, ⟨278, true, (8117/50000)⟩, ⟨127, false, (64563/100000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [68, 10, 100, 101, 55, 28, 27], ⟨346, true, (21099/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [68, 3, 98, 102, 33, 103], ⟨246, true, (66917/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [69, 4, 99, 103, 72, 95, 46], ⟨146, false, (626803/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 0,4, false⟩, [10, 18, 102, 103, 86, 37, 111], ⟨46, false, (20849/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [68, 96, 53, 45, 51, 48, 90], ⟨179, true, (24313/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,5, true⟩, [65, 90, 93, 97, 40, 56], ⟨57, true, (20279/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,6, false⟩, [66, 91, 94, 98, 49, 17, 112], ⟨67, true, (22527/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,6, true⟩, [67, 92, 95, 99, 5, 108, 105], ⟨267, true, (4101/40000)⟩⟩]
def state12 : List Endpoint := [⟨267, true, (4101/40000)⟩, ⟨67, true, (22527/200000)⟩, ⟨57, true, (20279/125000)⟩, ⟨179, true, (24313/250000)⟩, ⟨46, false, (20849/50000)⟩, ⟨146, false, (626803/1000000)⟩, ⟨246, true, (66917/500000)⟩, ⟨346, true, (21099/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,4, true⟩, [68, 93, 96, 100, 72, 104], ⟨347, false, (250701/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,5, true⟩, [69, 94, 97, 101, 37, 55], ⟨357, true, (21237/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [70, 95, 98, 102, 37, 105, 63], ⟨137, true, (33157/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [71, 96, 99, 103, 10, 51, 31], ⟨367, true, (35761/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [72, 97, 100, 104, 38, 62, 57], ⟨379, true, (183611/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 5,6, false⟩, [73, 98, 101, 105, 32, 25], ⟨567, true, (119859/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [74, 99, 102, 106, 32, 24, 51], ⟨167, true, (232339/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [75, 100, 103, 107, 31, 17, 51], ⟨679, true, (221467/1000000)⟩⟩]
def state13 : List Endpoint := [⟨679, true, (221467/1000000)⟩, ⟨167, true, (232339/1000000)⟩, ⟨567, true, (119859/1000000)⟩, ⟨379, true, (183611/1000000)⟩, ⟨367, true, (35761/250000)⟩, ⟨137, true, (33157/100000)⟩, ⟨357, true, (21237/200000)⟩, ⟨347, false, (250701/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨679, true, (221467/1000000)⟩, ⟨167, true, (232339/1000000)⟩, ⟨567, true, (119859/1000000)⟩, ⟨379, true, (183611/1000000)⟩, ⟨367, true, (35761/250000)⟩, ⟨137, true, (33157/100000)⟩, ⟨357, true, (21237/200000)⟩, ⟨347, false, (250701/1000000)⟩, ⟨267, true, (4101/40000)⟩, ⟨67, true, (22527/200000)⟩, ⟨57, true, (20279/125000)⟩, ⟨179, true, (24313/250000)⟩, ⟨46, false, (20849/50000)⟩, ⟨146, false, (626803/1000000)⟩, ⟨246, true, (66917/500000)⟩, ⟨346, true, (21099/125000)⟩, ⟨16, true, (127969/1000000)⟩, ⟨579, true, (117949/1000000)⟩, ⟨569, true, (211069/1000000)⟩, ⟨246, false, (170429/500000)⟩, ⟨378, true, (130131/1000000)⟩, ⟨279, false, (316861/500000)⟩, ⟨278, true, (8117/50000)⟩, ⟨247, true, (64273/500000)⟩, ⟨27, false, (274859/500000)⟩, ⟨56, true, (142511/1000000)⟩, ⟨26, false, (42679/200000)⟩, ⟨169, true, (48153/500000)⟩, ⟨467, true, (19549/200000)⟩, ⟨146, true, (440111/1000000)⟩, ⟨368, true, (126933/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨489, true, (167167/500000)⟩, ⟨148, true, (378519/1000000)⟩, ⟨239, true, (143319/500000)⟩, ⟨14, true, (211189/500000)⟩, ⟨258, true, (253797/1000000)⟩, ⟨257, true, (81051/500000)⟩, ⟨356, true, (154137/1000000)⟩, ⟨347, true, (20547/200000)⟩, ⟨46, true, (127659/1000000)⟩, ⟨149, true, (99033/1000000)⟩, ⟨129, true, (48807/500000)⟩, ⟨17, false, (281897/500000)⟩, ⟨489, false, (162605945791/250000000000)⟩, ⟨148, false, (140674487293/200000000000)⟩, ⟨458, false, (99665423141/250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (20550515423/25000000000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨345, false, (25532069711/50000000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨125, false, (413764206491/500000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (81298053931/125000000000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨48, false, (87667/125000)⟩, ⟨14, false, (374897/500000)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨37, false, (42676404093123/62750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25743655491/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (101370544741/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 29, 30, 33, 34, 36, 37, 38, 39, 40, 41, 49, 50, 54, 55, 56, 57, 59, 60, 64, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 116, 117, 119, 120, 121, 122, 123, 124, 126, 127, 129, 130] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,5, false⟩, [13, 1, 28, 77, 52, 83, 40], ⟨357, false, (256121/1000000)⟩⟩, ⟨.polynomial 71, [36, 59], ⟨248, true, (30543/250000)⟩⟩, ⟨.polynomial 72, [10, 30], ⟨124, true, (8839/12500)⟩⟩, ⟨.polynomial 73, [11, 31], ⟨249, true, (8839/12500)⟩⟩, ⟨.polynomial 74, [100, 46, 18], ⟨24, true, (354493/1000000)⟩⟩, ⟨.polynomial 75, [101, 14, 13], ⟨27, true, (963/3125)⟩⟩, ⟨.polynomial 76, [100, 48, 21], ⟨34, true, (389451/1000000)⟩⟩, ⟨.polynomial 77, [101, 23, 89], ⟨13, true, (313969/1000000)⟩⟩]
def state14 : List Endpoint := [⟨13, true, (313969/1000000)⟩, ⟨34, true, (389451/1000000)⟩, ⟨27, true, (963/3125)⟩, ⟨24, true, (354493/1000000)⟩, ⟨249, true, (8839/12500)⟩, ⟨124, true, (8839/12500)⟩, ⟨248, true, (30543/250000)⟩, ⟨357, false, (256121/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 78, [102, 17, 12], ⟨37, true, (348679/1000000)⟩⟩, ⟨.polynomial 79, [103, 100, 39], ⟨38, true, (312933/1000000)⟩⟩, ⟨.polynomial 80, [103, 20, 90], ⟨45, true, (43529/125000)⟩⟩, ⟨.polynomial 81, [34, 50, 91], ⟨245, true, (11989/31250)⟩⟩, ⟨.polynomial 82, [99, 97, 30], ⟨259, true, (397069/1000000)⟩⟩, ⟨.polynomial 83, [99, 21, 14], ⟨127, true, (53483/125000)⟩⟩, ⟨.polynomial 84, [22, 99, 14], ⟨279, true, (13031/31250)⟩⟩, ⟨.polynomial 85, [56, 21, 95], ⟨345, true, (1887/6250)⟩⟩]
def state15 : List Endpoint := [⟨345, true, (1887/6250)⟩, ⟨279, true, (13031/31250)⟩, ⟨127, true, (53483/125000)⟩, ⟨259, true, (397069/1000000)⟩, ⟨245, true, (11989/31250)⟩, ⟨45, true, (43529/125000)⟩, ⟨38, true, (312933/1000000)⟩, ⟨37, true, (348679/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 86, [57, 21, 93], ⟨134, true, (105461/200000)⟩⟩, ⟨.polynomial 87, [58, 20, 92], ⟨349, true, (189673/500000)⟩⟩, ⟨.polynomial 88, [98, 46, 20], ⟨456, true, (77651/250000)⟩⟩, ⟨.polynomial 89, [47, 94, 19], ⟨469, true, (103053/250000)⟩⟩, ⟨.polynomial 2, [15, 64, 117, 16, 78], ⟨29, true, (57419/500000)⟩⟩, ⟨.polynomial 3, [111, 19, 109, 18, 75], ⟨234, true, (59591/500000)⟩⟩, ⟨.polynomial 4, [10, 107, 18, 109, 77], ⟨246, true, (68229/500000)⟩⟩, ⟨.polynomial 5, [118, 107, 13, 7, 91], ⟨358, true, (17291/100000)⟩⟩]
def state16 : List Endpoint := [⟨358, true, (17291/100000)⟩, ⟨246, true, (68229/500000)⟩, ⟨234, true, (59591/500000)⟩, ⟨29, true, (57419/500000)⟩, ⟨469, true, (103053/250000)⟩, ⟨456, true, (77651/250000)⟩, ⟨349, true, (189673/500000)⟩, ⟨134, true, (105461/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 7, [16, 0, 14, 107, 91], ⟨138, true, (239001/1000000)⟩⟩, ⟨.polynomial 9, [20, 102, 118, 22, 89], ⟨247, true, (32919/250000)⟩⟩, ⟨.polynomial 90, [19, 105, 15, 110, 78], ⟨48, true, (138103/500000)⟩⟩, ⟨.polynomial 91, [20, 104, 120, 10, 91], ⟨347, true, (28427/250000)⟩⟩, ⟨.polynomial 92, [6, 107, 16, 112, 80], ⟨248, true, (134989/1000000)⟩⟩, ⟨.polynomial 14, [124, 108, 18, 5, 81], ⟨58, true, (78969/200000)⟩⟩, ⟨.polynomial 15, [19, 103, 0, 110, 78], ⟨57, true, (34669/200000)⟩⟩, ⟨.polynomial 18, [69, 109, 18, 110, 90], ⟨589, true, (194761/1000000)⟩⟩]
def state17 : List Endpoint := [⟨589, true, (194761/1000000)⟩, ⟨57, true, (34669/200000)⟩, ⟨58, true, (78969/200000)⟩, ⟨248, true, (134989/1000000)⟩, ⟨347, true, (28427/250000)⟩, ⟨48, true, (138103/500000)⟩, ⟨247, true, (32919/250000)⟩, ⟨138, true, (239001/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 93, [115, 112, 38, 113, 84], ⟨157, true, (7239/62500)⟩⟩, ⟨.polynomial 20, [17, 106, 9, 113, 81], ⟨357, true, (6923/62500)⟩⟩, ⟨.polynomial 21, [131, 77, 126, 31, 98], ⟨129, true, (9999/100000)⟩⟩, ⟨.polynomial 23, [27, 109, 127, 118, 97], ⟨139, true, (114819/1000000)⟩⟩, ⟨.polynomial 24, [26, 115, 6, 120, 99], ⟨358, true, (88423/500000)⟩⟩, ⟨.polynomial 26, [33, 111, 2, 115, 92], ⟨149, true, (25243/250000)⟩⟩, ⟨.polynomial 94, [35, 129, 73, 134, 9, 54, 92], ⟨46, true, (70567/500000)⟩⟩, ⟨.polynomial 95, [1, 135, 4, 0, 35, 55, 97], ⟨69, true, (13043/100000)⟩⟩]
def state18 : List Endpoint := [⟨69, true, (13043/100000)⟩, ⟨46, true, (70567/500000)⟩, ⟨149, true, (25243/250000)⟩, ⟨358, true, (88423/500000)⟩, ⟨139, true, (114819/1000000)⟩, ⟨129, true, (9999/100000)⟩, ⟨357, true, (6923/62500)⟩, ⟨157, true, (7239/62500)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 96, [124, 0, 74, 134, 22, 131, 52], ⟨389, true, (188263/1000000)⟩⟩, ⟨.polynomial 97, [120, 32, 4, 134, 125, 10, 93], ⟨78, true, (127143/500000)⟩⟩, ⟨.polynomial 31, [124, 38, 69, 20, 6, 19, 100], ⟨369, true, (21261/200000)⟩⟩, ⟨.polynomial 32, [116, 39, 11, 17, 60, 14, 102], ⟨789, true, (155549/1000000)⟩⟩, ⟨.polynomial 98, [128, 141, 17, 134, 34, 41, 112], ⟨128, true, (187413/500000)⟩⟩, ⟨.polynomial 99, [65, 141, 3, 134, 35, 53, 111], ⟨268, true, (99741/1000000)⟩⟩, ⟨.polynomial 100, [30, 131, 124, 135, 28, 133, 65], ⟨359, true, (211251/1000000)⟩⟩, ⟨.polynomial 33, [131, 26, 20, 83, 37, 43, 115], ⟨289, true, (189941/500000)⟩⟩]
def state19 : List Endpoint := [⟨289, true, (189941/500000)⟩, ⟨359, true, (211251/1000000)⟩, ⟨268, true, (99741/1000000)⟩, ⟨128, true, (187413/500000)⟩, ⟨789, true, (155549/1000000)⟩, ⟨369, true, (21261/200000)⟩, ⟨78, true, (127143/500000)⟩, ⟨389, true, (188263/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨289, true, (189941/500000)⟩, ⟨359, true, (211251/1000000)⟩, ⟨268, true, (99741/1000000)⟩, ⟨128, true, (187413/500000)⟩, ⟨789, true, (155549/1000000)⟩, ⟨369, true, (21261/200000)⟩, ⟨389, true, (188263/1000000)⟩, ⟨69, true, (13043/100000)⟩, ⟨46, true, (70567/500000)⟩, ⟨149, true, (25243/250000)⟩, ⟨358, true, (88423/500000)⟩, ⟨139, true, (114819/1000000)⟩, ⟨129, true, (9999/100000)⟩, ⟨357, true, (6923/62500)⟩, ⟨157, true, (7239/62500)⟩, ⟨57, true, (34669/200000)⟩, ⟨58, true, (78969/200000)⟩, ⟨248, true, (134989/1000000)⟩, ⟨347, true, (28427/250000)⟩, ⟨247, true, (32919/250000)⟩, ⟨138, true, (239001/1000000)⟩, ⟨246, true, (68229/500000)⟩, ⟨234, true, (59591/500000)⟩, ⟨469, true, (103053/250000)⟩, ⟨456, true, (77651/250000)⟩, ⟨134, true, (105461/200000)⟩, ⟨279, true, (13031/31250)⟩, ⟨127, true, (53483/125000)⟩, ⟨259, true, (397069/1000000)⟩, ⟨245, true, (11989/31250)⟩, ⟨38, true, (312933/1000000)⟩, ⟨34, true, (389451/1000000)⟩, ⟨27, true, (963/3125)⟩, ⟨24, true, (354493/1000000)⟩, ⟨249, true, (8839/12500)⟩, ⟨124, true, (8839/12500)⟩, ⟨357, false, (256121/1000000)⟩, ⟨137, true, (33157/100000)⟩, ⟨347, false, (250701/1000000)⟩, ⟨267, true, (4101/40000)⟩, ⟨67, true, (22527/200000)⟩, ⟨179, true, (24313/250000)⟩, ⟨346, true, (21099/125000)⟩, ⟨16, true, (127969/1000000)⟩, ⟨579, true, (117949/1000000)⟩, ⟨378, true, (130131/1000000)⟩, ⟨279, false, (316861/500000)⟩, ⟨278, true, (8117/50000)⟩, ⟨27, false, (274859/500000)⟩, ⟨56, true, (142511/1000000)⟩, ⟨26, false, (42679/200000)⟩, ⟨169, true, (48153/500000)⟩, ⟨146, true, (440111/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨239, true, (143319/500000)⟩, ⟨14, true, (211189/500000)⟩, ⟨17, false, (281897/500000)⟩, ⟨489, false, (162605945791/250000000000)⟩, ⟨148, false, (140674487293/200000000000)⟩, ⟨458, false, (99665423141/250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (20550515423/25000000000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨345, false, (25532069711/50000000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨125, false, (413764206491/500000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (81298053931/125000000000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨37, false, (42676404093123/62750000000000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25743655491/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (101370544741/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 25, 26, 28, 29, 31, 33, 34, 35, 36, 38, 41, 42, 43, 44, 45, 47, 53, 55, 56, 57, 59, 63, 64, 65, 68, 69, 70, 72, 73, 74, 75, 77, 79, 80, 81, 84, 85, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 101, [90, 94, 52, 28, 24, 12, 69], ⟨156, true, (124309/500000)⟩⟩, ⟨.polynomial 34, [58, 14, 87, 105, 103, 93, 66], ⟨17, true, (27299/100000)⟩⟩, ⟨.polynomial 102, [31, 22, 90, 101, 19, 94, 66], ⟨258, true, (67613/250000)⟩⟩, ⟨.polynomial 103, [99, 12, 97, 93, 31, 55, 73], ⟨569, true, (56099/250000)⟩⟩, ⟨.polynomial 104, [86, 38, 51, 91, 1, 88, 63], ⟨257, true, (40747/250000)⟩⟩, ⟨.polynomial 40, [27, 4, 30, 101, 104, 29, 75], ⟨356, true, (18917/100000)⟩⟩, ⟨.polynomial 105, [37, 88, 99, 21, 36, 95, 42], ⟨48, true, (63597/200000)⟩⟩, ⟨.polynomial 106, [29, 89, 100, 2, 104, 96, 43], ⟨248, true, (136227/1000000)⟩⟩]
def state20 : List Endpoint := [⟨248, true, (136227/1000000)⟩, ⟨48, true, (63597/200000)⟩, ⟨356, true, (18917/100000)⟩, ⟨257, true, (40747/250000)⟩, ⟨569, true, (56099/250000)⟩, ⟨258, true, (67613/250000)⟩, ⟨17, true, (27299/100000)⟩, ⟨156, true, (124309/500000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 107, [43, 90, 11, 97, 0, 22, 68], ⟨257, true, (165487/1000000)⟩⟩, ⟨.polynomial 108, [44, 53, 18, 0, 21, 98, 78], ⟨157, true, (15613/125000)⟩⟩, ⟨.polynomial 41, [2, 54, 10, 99, 44, 92, 69], ⟨257, true, (180127/1000000)⟩⟩, ⟨.polynomial 109, [36, 93, 31, 100, 104, 1, 71], ⟨357, true, (23567/200000)⟩⟩, ⟨.polynomial 110, [105, 55, 5, 103, 42, 64, 89], ⟨168, true, (43759/200000)⟩⟩, ⟨.polynomial 111, [42, 64, 100, 108, 41, 65, 82], ⟨156, true, (5031/20000)⟩⟩, ⟨.polynomial 112, [43, 55, 101, 41, 42, 100, 83], ⟨157, true, (65087/500000)⟩⟩, ⟨.polynomial 113, [108, 22, 8, 20, 45, 38, 92], ⟨689, true, (213581/1000000)⟩⟩]
def state21 : List Endpoint := [⟨689, true, (213581/1000000)⟩, ⟨157, true, (65087/500000)⟩, ⟨156, true, (5031/20000)⟩, ⟨168, true, (43759/200000)⟩, ⟨357, true, (23567/200000)⟩, ⟨257, true, (180127/1000000)⟩, ⟨157, true, (15613/125000)⟩, ⟨257, true, (165487/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 47, [38, 20, 50, 61, 72, 101, 79], ⟨278, true, (166923/1000000)⟩⟩, ⟨.polynomial 48, [104, 0, 45, 102, 51, 99, 88], ⟨789, true, (171323/1000000)⟩⟩, ⟨.polynomial 49, [108, 63, 110, 103, 43, 100, 83], ⟨178, true, (43579/200000)⟩⟩, ⟨.polynomial 114, [52, 60, 76, 45, 125, 103, 89], ⟨79, true, (250869/1000000)⟩⟩, ⟨.polynomial 50, [124, 2, 30, 0, 50, 64, 93], ⟨379, true, (49149/250000)⟩⟩, ⟨.polynomial 51, [126, 29, 42], ⟨24, true, (11581/31250)⟩⟩, ⟨.polynomial 115, [127, 122, 24], ⟨28, true, (285741/1000000)⟩⟩, ⟨.polynomial 52, [126, 31, 65], ⟨34, true, (201463/500000)⟩⟩]
def state22 : List Endpoint := [⟨34, true, (201463/500000)⟩, ⟨28, true, (285741/1000000)⟩, ⟨24, true, (11581/31250)⟩, ⟨379, true, (49149/250000)⟩, ⟨79, true, (250869/1000000)⟩, ⟨178, true, (43579/200000)⟩, ⟨789, true, (171323/1000000)⟩, ⟨278, true, (166923/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨34, true, (201463/500000)⟩, ⟨28, true, (285741/1000000)⟩, ⟨24, true, (11581/31250)⟩, ⟨379, true, (49149/250000)⟩, ⟨79, true, (250869/1000000)⟩, ⟨178, true, (43579/200000)⟩, ⟨789, true, (171323/1000000)⟩, ⟨689, true, (213581/1000000)⟩, ⟨157, true, (65087/500000)⟩, ⟨156, true, (5031/20000)⟩, ⟨168, true, (43759/200000)⟩, ⟨357, true, (23567/200000)⟩, ⟨257, true, (180127/1000000)⟩, ⟨248, true, (136227/1000000)⟩, ⟨48, true, (63597/200000)⟩, ⟨356, true, (18917/100000)⟩, ⟨569, true, (56099/250000)⟩, ⟨17, true, (27299/100000)⟩, ⟨359, true, (211251/1000000)⟩, ⟨268, true, (99741/1000000)⟩, ⟨369, true, (21261/200000)⟩, ⟨389, true, (188263/1000000)⟩, ⟨46, true, (70567/500000)⟩, ⟨149, true, (25243/250000)⟩, ⟨139, true, (114819/1000000)⟩, ⟨129, true, (9999/100000)⟩, ⟨57, true, (34669/200000)⟩, ⟨58, true, (78969/200000)⟩, ⟨347, true, (28427/250000)⟩, ⟨247, true, (32919/250000)⟩, ⟨138, true, (239001/1000000)⟩, ⟨246, true, (68229/500000)⟩, ⟨234, true, (59591/500000)⟩, ⟨279, true, (13031/31250)⟩, ⟨127, true, (53483/125000)⟩, ⟨38, true, (312933/1000000)⟩, ⟨27, true, (963/3125)⟩, ⟨249, true, (8839/12500)⟩, ⟨124, true, (8839/12500)⟩, ⟨137, true, (33157/100000)⟩, ⟨347, false, (250701/1000000)⟩, ⟨267, true, (4101/40000)⟩, ⟨67, true, (22527/200000)⟩, ⟨378, true, (130131/1000000)⟩, ⟨279, false, (316861/500000)⟩, ⟨27, false, (274859/500000)⟩, ⟨56, true, (142511/1000000)⟩, ⟨26, false, (42679/200000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨17, false, (281897/500000)⟩, ⟨489, false, (162605945791/250000000000)⟩, ⟨148, false, (140674487293/200000000000)⟩, ⟨458, false, (99665423141/250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (20550515423/25000000000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨345, false, (25532069711/50000000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨125, false, (413764206491/500000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (81298053931/125000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨37, false, (42676404093123/62750000000000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25743655491/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (101370544741/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 16, 17, 18, 20, 22, 25, 26, 29, 30, 32, 33, 35, 36, 39, 40, 42, 43, 44, 45, 46, 50, 51, 54, 56, 58, 59, 61, 62, 63, 64, 69, 70, 72, 73, 74, 77, 78, 79, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 53, [94, 26, 81], ⟨45, true, (71869/200000)⟩⟩, ⟨.polynomial 54, [95, 18, 79], ⟨14, true, (45899/100000)⟩⟩, ⟨.polynomial 55, [96, 6, 78], ⟨49, true, (436869/1000000)⟩⟩, ⟨.polynomial 56, [93, 89, 23], ⟨239, true, (58461/200000)⟩⟩, ⟨.polynomial 57, [33, 16, 85], ⟨245, true, (404803/1000000)⟩⟩, ⟨.polynomial 116, [0, 67, 54], ⟨259, false, (720169/1000000)⟩⟩, ⟨.polynomial 117, [94, 93, 15], ⟨125, true, (8751/20000)⟩⟩, ⟨.polynomial 58, [95, 93, 23], ⟨259, true, (102599/250000)⟩⟩]
def state23 : List Endpoint := [⟨259, true, (102599/250000)⟩, ⟨125, true, (8751/20000)⟩, ⟨259, false, (720169/1000000)⟩, ⟨245, true, (404803/1000000)⟩, ⟨239, true, (58461/200000)⟩, ⟨49, true, (436869/1000000)⟩, ⟨14, true, (45899/100000)⟩, ⟨45, true, (71869/200000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 60, [95, 27, 18], ⟨128, true, (25721/62500)⟩⟩, ⟨.polynomial 118, [28, 95, 16], ⟨289, true, (203161/500000)⟩⟩, ⟨.polynomial 61, [38, 21, 91], ⟨345, true, (324543/1000000)⟩⟩, ⟨.polynomial 119, [69, 61, 91], ⟨358, false, (240321/500000)⟩⟩, ⟨.polynomial 62, [40, 51, 90], ⟨134, true, (269139/500000)⟩⟩, ⟨.polynomial 63, [41, 16, 89], ⟨349, true, (50413/125000)⟩⟩, ⟨.polynomial 64, [92, 91, 19], ⟨148, true, (80779/200000)⟩⟩, ⟨.polynomial 65, [92, 91, 21], ⟨489, true, (357323/1000000)⟩⟩]
def state24 : List Endpoint := [⟨489, true, (357323/1000000)⟩, ⟨148, true, (80779/200000)⟩, ⟨349, true, (50413/125000)⟩, ⟨134, true, (269139/500000)⟩, ⟨358, false, (240321/500000)⟩, ⟨345, true, (324543/1000000)⟩, ⟨289, true, (203161/500000)⟩, ⟨128, true, (25721/62500)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 120, [52, 60], ⟨29, true, (58631/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [88, 105, 63, 114, 17, 49, 6], ⟨346, true, (11569/62500)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [63, 59, 60, 115, 53, 107, 61], ⟨368, true, (1403/10000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [89, 38, 111, 116, 17, 57, 4], ⟨146, true, (465997/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [90, 39, 112, 117, 114, 49, 97], ⟨467, true, (99629/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [91, 40, 113, 118, 18, 58, 5], ⟨469, true, (215951/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [92, 41, 114, 119, 26, 55, 28], ⟨679, true, (114027/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [92, 5, 45, 118, 116, 47, 46], ⟨169, true, (19533/200000)⟩⟩]
def state25 : List Endpoint := [⟨169, true, (19533/200000)⟩, ⟨679, true, (114027/500000)⟩, ⟨469, true, (215951/500000)⟩, ⟨467, true, (99629/1000000)⟩, ⟨146, true, (465997/1000000)⟩, ⟨368, true, (1403/10000)⟩, ⟨346, true, (11569/62500)⟩, ⟨29, true, (58631/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [91, 5, 116, 119, 120, 51], ⟨56, true, (37047/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [91, 103, 42, 119, 27, 63], ⟨247, true, (133673/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [92, 104, 43, 120, 27, 39, 17], ⟨278, true, (188919/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [93, 105, 44, 121, 10, 89, 52], ⟨279, false, (25269/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [94, 106, 45, 122, 28, 15], ⟨347, true, (116741/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [95, 107, 46, 123, 64, 114, 59], ⟨378, true, (34597/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [95, 113, 117, 120, 42, 41, 38], ⟨567, true, (64253/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [94, 11, 118, 62, 94], ⟨126, false, (135757/500000)⟩⟩]
def state26 : List Endpoint := [⟨126, false, (135757/500000)⟩, ⟨567, true, (64253/500000)⟩, ⟨378, true, (34597/250000)⟩, ⟨347, true, (116741/1000000)⟩, ⟨279, false, (25269/40000)⟩, ⟨278, true, (188919/1000000)⟩, ⟨247, true, (133673/1000000)⟩, ⟨56, true, (37047/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [95, 12, 119, 63, 94, 57], ⟨269, false, (64131/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [96, 13, 120, 64, 25, 112, 108], ⟨569, true, (131117/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [97, 112, 68, 8, 26, 113, 109], ⟨579, true, (63387/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [97, 13, 121, 66, 133, 33, 128], ⟨16, true, (8241/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [97, 45, 123, 124, 68, 25, 23], ⟨346, true, (2367/12500)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [31, 3, 123, 125, 32, 74], ⟨246, true, (143589/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [32, 4, 124, 126, 101, 120, 61], ⟨146, false, (309293/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,8, true⟩, [33, 5, 125, 127, 52, 119, 23], ⟨468, true, (36643/200000)⟩⟩]
def state27 : List Endpoint := [⟨468, true, (36643/200000)⟩, ⟨146, false, (309293/500000)⟩, ⟨246, true, (143589/1000000)⟩, ⟨346, true, (2367/12500)⟩, ⟨16, true, (8241/62500)⟩, ⟨579, true, (63387/500000)⟩, ⟨569, true, (131117/500000)⟩, ⟨269, false, (64131/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 0,4, false⟩, [12, 17, 126, 81, 112, 134, 37], ⟨46, false, (391847/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 1,8, false⟩, [13, 18, 127, 82, 101, 46, 114], ⟨168, false, (66413/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [100, 123, 53, 13, 66, 65, 117], ⟨179, true, (98813/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [97, 117, 120, 124, 43, 139, 78], ⟨37, true, (94791/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,5, true⟩, [98, 118, 121, 125, 43, 71], ⟨57, true, (175937/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,6, false⟩, [99, 119, 122, 126, 67, 20, 137], ⟨67, true, (117103/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,1, true⟩, [100, 120, 123, 127, 84, 39, 37], ⟨127, true, (243279/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,6, true⟩, [101, 121, 124, 128, 9, 135, 66], ⟨267, true, (106373/1000000)⟩⟩]
def state28 : List Endpoint := [⟨267, true, (106373/1000000)⟩, ⟨127, true, (243279/500000)⟩, ⟨67, true, (117103/1000000)⟩, ⟨57, true, (175937/1000000)⟩, ⟨37, true, (94791/250000)⟩, ⟨179, true, (98813/1000000)⟩, ⟨168, false, (66413/125000)⟩, ⟨46, false, (391847/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨267, true, (106373/1000000)⟩, ⟨127, true, (243279/500000)⟩, ⟨67, true, (117103/1000000)⟩, ⟨57, true, (175937/1000000)⟩, ⟨37, true, (94791/250000)⟩, ⟨179, true, (98813/1000000)⟩, ⟨168, false, (66413/125000)⟩, ⟨46, false, (391847/1000000)⟩, ⟨468, true, (36643/200000)⟩, ⟨146, false, (309293/500000)⟩, ⟨246, true, (143589/1000000)⟩, ⟨346, true, (2367/12500)⟩, ⟨16, true, (8241/62500)⟩, ⟨579, true, (63387/500000)⟩, ⟨569, true, (131117/500000)⟩, ⟨269, false, (64131/250000)⟩, ⟨126, false, (135757/500000)⟩, ⟨567, true, (64253/500000)⟩, ⟨378, true, (34597/250000)⟩, ⟨347, true, (116741/1000000)⟩, ⟨278, true, (188919/1000000)⟩, ⟨169, true, (19533/200000)⟩, ⟨469, true, (215951/500000)⟩, ⟨467, true, (99629/1000000)⟩, ⟨146, true, (465997/1000000)⟩, ⟨368, true, (1403/10000)⟩, ⟨489, true, (357323/1000000)⟩, ⟨148, true, (80779/200000)⟩, ⟨349, true, (50413/125000)⟩, ⟨134, true, (269139/500000)⟩, ⟨358, false, (240321/500000)⟩, ⟨289, true, (203161/500000)⟩, ⟨259, true, (102599/250000)⟩, ⟨259, false, (720169/1000000)⟩, ⟨239, true, (58461/200000)⟩, ⟨14, true, (45899/100000)⟩, ⟨178, true, (43579/200000)⟩, ⟨689, true, (213581/1000000)⟩, ⟨156, true, (5031/20000)⟩, ⟨168, true, (43759/200000)⟩, ⟨357, true, (23567/200000)⟩, ⟨257, true, (180127/1000000)⟩, ⟨248, true, (136227/1000000)⟩, ⟨48, true, (63597/200000)⟩, ⟨356, true, (18917/100000)⟩, ⟨359, true, (211251/1000000)⟩, ⟨389, true, (188263/1000000)⟩, ⟨46, true, (70567/500000)⟩, ⟨149, true, (25243/250000)⟩, ⟨129, true, (9999/100000)⟩, ⟨138, true, (239001/1000000)⟩, ⟨249, true, (8839/12500)⟩, ⟨124, true, (8839/12500)⟩, ⟨347, false, (250701/1000000)⟩, ⟨26, false, (42679/200000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨17, false, (281897/500000)⟩, ⟨489, false, (162605945791/250000000000)⟩, ⟨148, false, (140674487293/200000000000)⟩, ⟨458, false, (99665423141/250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (20550515423/25000000000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨345, false, (25532069711/50000000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨125, false, (413764206491/500000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (81298053931/125000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨37, false, (42676404093123/62750000000000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25743655491/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (101370544741/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 24, 26, 27, 28, 29, 32, 33, 34, 35, 36, 38, 40, 42, 44, 46, 53, 55, 57, 58, 59, 60, 61, 62, 63, 66, 69, 70, 71, 73, 78, 85, 86, 88, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [61, 80, 83, 87, 51, 32, 31], ⟨279, true, (238721/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [62, 81, 84, 88, 30, 91, 51], ⟨137, true, (11473/31250)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [63, 82, 85, 89, 13, 46, 27], ⟨367, true, (32629/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,8, true⟩, [64, 83, 86, 90, 60, 33], ⟨378, false, (314481/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [65, 84, 87, 91, 32, 49, 50], ⟨379, true, (24379/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [66, 85, 88, 92, 29, 43, 44], ⟨167, true, (284103/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [67, 86, 89, 93, 28, 20, 43], ⟨679, true, (13793/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, true⟩, [16, 1, 30, 91, 86, 62, 61], ⟨27, false, (547319/1000000)⟩⟩]
def state29 : List Endpoint := [⟨27, false, (547319/1000000)⟩, ⟨679, true, (13793/50000)⟩, ⟨167, true, (284103/1000000)⟩, ⟨379, true, (24379/100000)⟩, ⟨378, false, (314481/1000000)⟩, ⟨367, true, (32629/200000)⟩, ⟨137, true, (11473/31250)⟩, ⟨279, true, (238721/500000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [17, 2, 31, 92, 60, 18], ⟨247, true, (5419/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [18, 3, 32, 93, 79, 25], ⟨127, false, (321317/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [19, 4, 33, 94, 79, 59, 25], ⟨279, false, (125131/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, false⟩, [20, 5, 34, 95, 76, 101, 55], ⟨357, false, (244429/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, false⟩, [21, 6, 35, 96, 76, 101], ⟨137, false, (292867/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [22, 7, 36, 97, 22], ⟨167, false, (425957/1000000)⟩⟩, ⟨.polynomial 73, [14, 37], ⟨249, true, (178213/250000)⟩⟩, ⟨.polynomial 74, [118, 62, 25], ⟨24, true, (377723/1000000)⟩⟩]
def state30 : List Endpoint := [⟨24, true, (377723/1000000)⟩, ⟨249, true, (178213/250000)⟩, ⟨167, false, (425957/1000000)⟩, ⟨137, false, (292867/500000)⟩, ⟨357, false, (244429/1000000)⟩, ⟨279, false, (125131/200000)⟩, ⟨127, false, (321317/500000)⟩, ⟨247, true, (5419/40000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 76, [117, 63, 27], ⟨34, true, (211747/500000)⟩⟩, ⟨.polynomial 77, [118, 29, 106], ⟨13, true, (9933/31250)⟩⟩, ⟨.polynomial 79, [119, 116, 43], ⟨38, true, (3263/10000)⟩⟩, ⟨.polynomial 80, [119, 22, 106], ⟨45, true, (361937/1000000)⟩⟩, ⟨.polynomial 81, [11, 61, 107], ⟨245, true, (204301/500000)⟩⟩, ⟨.polynomial 121, [12, 22, 105], ⟨124, true, (715033/1000000)⟩⟩, ⟨.polynomial 82, [116, 114, 36], ⟨259, true, (224117/500000)⟩⟩, ⟨.polynomial 85, [42, 63, 110], ⟨345, true, (40947/125000)⟩⟩]
def state31 : List Endpoint := [⟨345, true, (40947/125000)⟩, ⟨259, true, (224117/500000)⟩, ⟨124, true, (715033/1000000)⟩, ⟨245, true, (204301/500000)⟩, ⟨45, true, (361937/1000000)⟩, ⟨38, true, (3263/10000)⟩, ⟨13, true, (9933/31250)⟩, ⟨34, true, (211747/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 86, [43, 22, 108], ⟨134, true, (576877/1000000)⟩⟩, ⟨.polynomial 87, [44, 20, 107], ⟨349, true, (453531/1000000)⟩⟩, ⟨.polynomial 88, [113, 49, 43], ⟨456, true, (64227/200000)⟩⟩, ⟨.polynomial 122, [111, 50, 21], ⟨146, true, (119183/250000)⟩⟩, ⟨.polynomial 89, [51, 110, 21], ⟨469, true, (468489/1000000)⟩⟩, ⟨.polynomial 2, [13, 78, 133, 14, 99], ⟨29, true, (11907/100000)⟩⟩, ⟨.polynomial 3, [127, 72, 125, 8, 97], ⟨234, true, (124741/1000000)⟩⟩, ⟨.polynomial 4, [10, 123, 16, 125, 64], ⟨246, true, (7241/50000)⟩⟩]
def state32 : List Endpoint := [⟨246, true, (7241/50000)⟩, ⟨234, true, (124741/1000000)⟩, ⟨29, true, (11907/100000)⟩, ⟨469, true, (468489/1000000)⟩, ⟨146, true, (119183/250000)⟩, ⟨456, true, (64227/200000)⟩, ⟨349, true, (453531/1000000)⟩, ⟨134, true, (576877/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨246, true, (7241/50000)⟩, ⟨234, true, (124741/1000000)⟩, ⟨29, true, (11907/100000)⟩, ⟨469, true, (468489/1000000)⟩, ⟨146, true, (119183/250000)⟩, ⟨456, true, (64227/200000)⟩, ⟨349, true, (453531/1000000)⟩, ⟨134, true, (576877/1000000)⟩, ⟨345, true, (40947/125000)⟩, ⟨259, true, (224117/500000)⟩, ⟨124, true, (715033/1000000)⟩, ⟨245, true, (204301/500000)⟩, ⟨45, true, (361937/1000000)⟩, ⟨38, true, (3263/10000)⟩, ⟨13, true, (9933/31250)⟩, ⟨34, true, (211747/500000)⟩, ⟨24, true, (377723/1000000)⟩, ⟨249, true, (178213/250000)⟩, ⟨167, false, (425957/1000000)⟩, ⟨137, false, (292867/500000)⟩, ⟨357, false, (244429/1000000)⟩, ⟨279, false, (125131/200000)⟩, ⟨127, false, (321317/500000)⟩, ⟨27, false, (547319/1000000)⟩, ⟨679, true, (13793/50000)⟩, ⟨379, true, (24379/100000)⟩, ⟨378, false, (314481/1000000)⟩, ⟨367, true, (32629/200000)⟩, ⟨137, true, (11473/31250)⟩, ⟨279, true, (238721/500000)⟩, ⟨267, true, (106373/1000000)⟩, ⟨127, true, (243279/500000)⟩, ⟨67, true, (117103/1000000)⟩, ⟨37, true, (94791/250000)⟩, ⟨179, true, (98813/1000000)⟩, ⟨168, false, (66413/125000)⟩, ⟨46, false, (391847/1000000)⟩, ⟨468, true, (36643/200000)⟩, ⟨146, false, (309293/500000)⟩, ⟨16, true, (8241/62500)⟩, ⟨579, true, (63387/500000)⟩, ⟨378, true, (34597/250000)⟩, ⟨278, true, (188919/1000000)⟩, ⟨169, true, (19533/200000)⟩, ⟨467, true, (99629/1000000)⟩, ⟨489, true, (357323/1000000)⟩, ⟨148, true, (80779/200000)⟩, ⟨259, false, (720169/1000000)⟩, ⟨239, true, (58461/200000)⟩, ⟨14, true, (45899/100000)⟩, ⟨178, true, (43579/200000)⟩, ⟨689, true, (213581/1000000)⟩, ⟨168, true, (43759/200000)⟩, ⟨257, true, (180127/1000000)⟩, ⟨48, true, (63597/200000)⟩, ⟨149, true, (25243/250000)⟩, ⟨347, false, (250701/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨17, false, (281897/500000)⟩, ⟨489, false, (162605945791/250000000000)⟩, ⟨148, false, (140674487293/200000000000)⟩, ⟨458, false, (99665423141/250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (20550515423/25000000000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨345, false, (25532069711/50000000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨125, false, (413764206491/500000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (81298053931/125000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨37, false, (42676404093123/62750000000000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25743655491/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (101370544741/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 44, 45, 50, 52, 53, 55, 58, 59, 65, 66, 67, 68, 69, 71, 73, 75, 80, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 5, [102, 91, 13, 8, 78], ⟨358, true, (188059/1000000)⟩⟩, ⟨.polynomial 123, [15, 92, 14, 8, 79], ⟨138, true, (265921/1000000)⟩⟩, ⟨.polynomial 91, [17, 86, 102, 9, 77], ⟨347, true, (1551/12500)⟩⟩, ⟨.polynomial 92, [4, 89, 14, 94, 70], ⟨248, true, (142571/1000000)⟩⟩, ⟨.polynomial 20, [12, 85, 3, 91, 67], ⟨357, true, (120287/1000000)⟩⟩, ⟨.polynomial 21, [109, 60, 104, 15, 80], ⟨129, true, (25303/250000)⟩⟩, ⟨.polynomial 124, [20, 40, 105, 34, 66], ⟨139, true, (116269/1000000)⟩⟩, ⟨.polynomial 125, [59, 41, 50, 57, 25], ⟨189, true, (20143/200000)⟩⟩]
def state33 : List Endpoint := [⟨189, true, (20143/200000)⟩, ⟨139, true, (116269/1000000)⟩, ⟨129, true, (25303/250000)⟩, ⟨357, true, (120287/1000000)⟩, ⟨248, true, (142571/1000000)⟩, ⟨347, true, (1551/12500)⟩, ⟨138, true, (265921/1000000)⟩, ⟨358, true, (188059/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 126, [41, 95, 108, 3, 64], ⟨57, true, (46319/250000)⟩⟩, ⟨.polynomial 127, [40, 53, 39, 93, 27], ⟨247, true, (137027/1000000)⟩⟩, ⟨.polynomial 128, [7, 91, 51, 97, 30], ⟨478, true, (99863/1000000)⟩⟩, ⟨.polynomial 129, [59, 96, 20, 17, 82], ⟨359, true, (4111/15625)⟩⟩, ⟨.polynomial 26, [29, 94, 6, 97, 59], ⟨149, true, (841/8000)⟩⟩, ⟨.polynomial 130, [24, 112, 22, 62, 71, 70, 84], ⟨15, true, (41493/200000)⟩⟩, ⟨.polynomial 94, [24, 112, 60, 117, 10, 53, 83], ⟨46, true, (146649/1000000)⟩⟩, ⟨.polynomial 95, [2, 118, 9, 0, 32, 54, 87], ⟨69, true, (135717/1000000)⟩⟩]
def state34 : List Endpoint := [⟨69, true, (135717/1000000)⟩, ⟨46, true, (146649/1000000)⟩, ⟨15, true, (41493/200000)⟩, ⟨149, true, (841/8000)⟩, ⟨359, true, (4111/15625)⟩, ⟨478, true, (99863/1000000)⟩, ⟨247, true, (137027/1000000)⟩, ⟨57, true, (46319/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 131, [23, 114, 62, 117, 107, 55, 80], ⟨46, true, (74981/500000)⟩⟩, ⟨.polynomial 96, [108, 1, 62, 118, 23, 115, 53], ⟨389, true, (14041/62500)⟩⟩, ⟨.polynomial 97, [104, 51, 17, 118, 109, 9, 85], ⟨78, true, (275157/1000000)⟩⟩, ⟨.polynomial 99, [60, 122, 0, 115, 32, 49, 96], ⟨268, true, (21517/200000)⟩⟩, ⟨.polynomial 33, [111, 22, 74, 68, 33, 37, 98], ⟨289, true, (6422/15625)⟩⟩, ⟨.polynomial 132, [33, 113, 26, 23, 4, 30, 92], ⟨56, true, (158813/1000000)⟩⟩, ⟨.polynomial 101, [110, 114, 26, 31, 27, 16, 93], ⟨156, true, (294713/1000000)⟩⟩, ⟨.polynomial 34, [72, 18, 107, 125, 123, 113, 90], ⟨17, true, (18093/62500)⟩⟩]
def state35 : List Endpoint := [⟨17, true, (18093/62500)⟩, ⟨156, true, (294713/1000000)⟩, ⟨56, true, (158813/1000000)⟩, ⟨289, true, (6422/15625)⟩, ⟨268, true, (21517/200000)⟩, ⟨78, true, (275157/1000000)⟩, ⟨389, true, (14041/62500)⟩, ⟨46, true, (74981/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 133, [58, 120, 53, 113, 18, 51, 46], ⟨369, true, (3409/31250)⟩⟩, ⟨.polynomial 134, [39, 14, 23, 125, 38, 109, 81], ⟨18, true, (346303/1000000)⟩⟩, ⟨.polynomial 40, [27, 3, 33, 120, 123, 31, 98], ⟨356, true, (205967/1000000)⟩⟩, ⟨.polynomial 105, [42, 108, 118, 18, 40, 114, 47], ⟨48, true, (177887/500000)⟩⟩, ⟨.polynomial 106, [29, 109, 119, 81, 123, 115, 48], ⟨248, true, (7569/50000)⟩⟩, ⟨.polynomial 108, [39, 69, 16, 82, 23, 116, 100], ⟨157, true, (33961/250000)⟩⟩, ⟨.polynomial 41, [1, 70, 9, 117, 47, 111, 91], ⟨257, true, (190199/1000000)⟩⟩, ⟨.polynomial 109, [38, 112, 29, 118, 122, 1, 93], ⟨357, true, (32349/250000)⟩⟩]
def state36 : List Endpoint := [⟨357, true, (32349/250000)⟩, ⟨257, true, (190199/1000000)⟩, ⟨157, true, (33961/250000)⟩, ⟨248, true, (7569/50000)⟩, ⟨48, true, (177887/500000)⟩, ⟨356, true, (205967/1000000)⟩, ⟨18, true, (346303/1000000)⟩, ⟨369, true, (3409/31250)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨357, true, (32349/250000)⟩, ⟨257, true, (190199/1000000)⟩, ⟨248, true, (7569/50000)⟩, ⟨48, true, (177887/500000)⟩, ⟨356, true, (205967/1000000)⟩, ⟨18, true, (346303/1000000)⟩, ⟨369, true, (3409/31250)⟩, ⟨17, true, (18093/62500)⟩, ⟨56, true, (158813/1000000)⟩, ⟨268, true, (21517/200000)⟩, ⟨389, true, (14041/62500)⟩, ⟨46, true, (74981/500000)⟩, ⟨15, true, (41493/200000)⟩, ⟨149, true, (841/8000)⟩, ⟨359, true, (4111/15625)⟩, ⟨478, true, (99863/1000000)⟩, ⟨247, true, (137027/1000000)⟩, ⟨57, true, (46319/250000)⟩, ⟨189, true, (20143/200000)⟩, ⟨139, true, (116269/1000000)⟩, ⟨129, true, (25303/250000)⟩, ⟨347, true, (1551/12500)⟩, ⟨138, true, (265921/1000000)⟩, ⟨246, true, (7241/50000)⟩, ⟨469, true, (468489/1000000)⟩, ⟨146, true, (119183/250000)⟩, ⟨134, true, (576877/1000000)⟩, ⟨259, true, (224117/500000)⟩, ⟨245, true, (204301/500000)⟩, ⟨38, true, (3263/10000)⟩, ⟨24, true, (377723/1000000)⟩, ⟨249, true, (178213/250000)⟩, ⟨137, false, (292867/500000)⟩, ⟨357, false, (244429/1000000)⟩, ⟨279, false, (125131/200000)⟩, ⟨127, false, (321317/500000)⟩, ⟨27, false, (547319/1000000)⟩, ⟨679, true, (13793/50000)⟩, ⟨379, true, (24379/100000)⟩, ⟨378, false, (314481/1000000)⟩, ⟨137, true, (11473/31250)⟩, ⟨279, true, (238721/500000)⟩, ⟨267, true, (106373/1000000)⟩, ⟨127, true, (243279/500000)⟩, ⟨67, true, (117103/1000000)⟩, ⟨179, true, (98813/1000000)⟩, ⟨168, false, (66413/125000)⟩, ⟨468, true, (36643/200000)⟩, ⟨146, false, (309293/500000)⟩, ⟨16, true, (8241/62500)⟩, ⟨579, true, (63387/500000)⟩, ⟨378, true, (34597/250000)⟩, ⟨278, true, (188919/1000000)⟩, ⟨169, true, (19533/200000)⟩, ⟨467, true, (99629/1000000)⟩, ⟨14, true, (45899/100000)⟩, ⟨689, true, (213581/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨489, false, (162605945791/250000000000)⟩, ⟨148, false, (140674487293/200000000000)⟩, ⟨458, false, (99665423141/250000000000)⟩, ⟨349, false, (20550515423/25000000000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨345, false, (25532069711/50000000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨125, false, (413764206491/500000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (81298053931/125000000000)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25743655491/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (101370544741/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 3, 4, 5, 6, 7, 8, 10, 12, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 32, 35, 36, 39, 41, 43, 45, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 81, 83, 89, 90, 91, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 135, [47, 50, 56, 82, 24, 77, 60], ⟨567, true, (26647/200000)⟩⟩, ⟨.polynomial 136, [26, 28, 89, 82, 24, 79, 71], ⟨569, true, (269809/1000000)⟩⟩, ⟨.polynomial 110, [88, 51, 5, 86, 31, 27, 76], ⟨168, true, (2453/10000)⟩⟩, ⟨.polynomial 137, [89, 91, 5, 87, 93, 28, 49], ⟨234, true, (7889/62500)⟩⟩, ⟨.polynomial 111, [32, 57, 85, 92, 31, 29, 73], ⟨156, true, (299373/1000000)⟩⟩, ⟨.polynomial 112, [33, 50, 86, 48, 32, 85, 74], ⟨157, true, (18167/125000)⟩⟩, ⟨.polynomial 138, [36, 59, 61, 93, 105, 30, 76], ⟨69, true, (17613/125000)⟩⟩, ⟨.polynomial 113, [93, 0, 10, 13, 36, 31, 81], ⟨689, true, (15627/62500)⟩⟩]
def state37 : List Endpoint := [⟨689, true, (15627/62500)⟩, ⟨69, true, (17613/125000)⟩, ⟨157, true, (18167/125000)⟩, ⟨156, true, (299373/1000000)⟩, ⟨234, true, (7889/62500)⟩, ⟨168, true, (2453/10000)⟩, ⟨569, true, (269809/1000000)⟩, ⟨567, true, (26647/200000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 48, [89, 60, 35, 23, 39, 85, 79], ⟨789, true, (37283/200000)⟩⟩, ⟨.polynomial 49, [92, 60, 94, 24, 35, 86, 74], ⟨178, true, (235577/1000000)⟩⟩, ⟨.polynomial 114, [40, 55, 65, 51, 109, 89, 80], ⟨79, true, (60669/200000)⟩⟩, ⟨.polynomial 139, [68, 66, 81], ⟨24, false, (663979/1000000)⟩⟩, ⟨.polynomial 139, [42, 69, 82], ⟨14, false, (372623/500000)⟩⟩, ⟨.polynomial 51, [111, 24, 36], ⟨24, true, (193891/500000)⟩⟩, ⟨.polynomial 140, [112, 22, 103], ⟨25, true, (344813/1000000)⟩⟩, ⟨.polynomial 115, [113, 108, 24], ⟨28, true, (58717/200000)⟩⟩]
def state38 : List Endpoint := [⟨28, true, (58717/200000)⟩, ⟨25, true, (344813/1000000)⟩, ⟨24, true, (193891/500000)⟩, ⟨14, false, (372623/500000)⟩, ⟨24, false, (663979/1000000)⟩, ⟨79, true, (60669/200000)⟩, ⟨178, true, (235577/1000000)⟩, ⟨789, true, (37283/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 141, [45, 19, 75], ⟨34, true, (216537/500000)⟩⟩, ⟨.polynomial 53, [112, 34, 99], ⟨45, true, (92819/250000)⟩⟩, ⟨.polynomial 54, [113, 25, 98], ⟨14, true, (14859/31250)⟩⟩, ⟨.polynomial 54, [6, 114, 99], ⟨17, false, (279623/500000)⟩⟩, ⟨.polynomial 55, [115, 9, 99], ⟨49, true, (97869/200000)⟩⟩, ⟨.polynomial 57, [37, 22, 103], ⟨245, true, (210113/500000)⟩⟩, ⟨.polynomial 116, [91, 49, 80], ⟨245, false, (338369/500000)⟩⟩, ⟨.polynomial 116, [1, 92, 81], ⟨259, false, (352373/500000)⟩⟩]
def state39 : List Endpoint := [⟨259, false, (352373/500000)⟩, ⟨245, false, (338369/500000)⟩, ⟨245, true, (210113/500000)⟩, ⟨49, true, (97869/200000)⟩, ⟨17, false, (279623/500000)⟩, ⟨14, true, (14859/31250)⟩, ⟨45, true, (92819/250000)⟩, ⟨34, true, (216537/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 142, [40, 67, 104], ⟨124, true, (143317/200000)⟩⟩, ⟨.polynomial 117, [114, 113, 20], ⟨125, true, (485373/1000000)⟩⟩, ⟨.polynomial 58, [115, 113, 24], ⟨259, true, (455809/1000000)⟩⟩, ⟨.polynomial 60, [115, 36, 24], ⟨128, true, (89177/200000)⟩⟩, ⟨.polynomial 118, [37, 115, 20], ⟨289, true, (450617/1000000)⟩⟩, ⟨.polynomial 61, [50, 29, 111], ⟨345, true, (86619/250000)⟩⟩, ⟨.polynomial 62, [51, 70, 110], ⟨134, true, (73027/125000)⟩⟩, ⟨.polynomial 63, [52, 69, 110], ⟨349, true, (46087/100000)⟩⟩]
def state40 : List Endpoint := [⟨349, true, (46087/100000)⟩, ⟨134, true, (73027/125000)⟩, ⟨345, true, (86619/250000)⟩, ⟨289, true, (450617/1000000)⟩, ⟨128, true, (89177/200000)⟩, ⟨259, true, (455809/1000000)⟩, ⟨125, true, (485373/1000000)⟩, ⟨124, true, (143317/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 143, [65, 71, 109], ⟨358, false, (46591/100000)⟩⟩, ⟨.polynomial 144, [65, 72, 23], ⟨138, false, (332319/500000)⟩⟩, ⟨.polynomial 145, [116, 88, 33], ⟨456, true, (40733/125000)⟩⟩, ⟨.polynomial 146, [117, 50, 112], ⟨458, true, (285863/1000000)⟩⟩, ⟨.polynomial 64, [116, 51, 26], ⟨148, true, (10711/25000)⟩⟩, ⟨.polynomial 65, [52, 116, 28], ⟨489, true, (189639/500000)⟩⟩, ⟨.polynomial 147, [3, 86], ⟨145, true, (128821/1000000)⟩⟩, ⟨.polynomial 148, [9], ⟨135, false, (163381/250000)⟩⟩]
def state41 : List Endpoint := [⟨135, false, (163381/250000)⟩, ⟨145, true, (128821/1000000)⟩, ⟨489, true, (189639/500000)⟩, ⟨148, true, (10711/25000)⟩, ⟨458, true, (285863/1000000)⟩, ⟨456, true, (40733/125000)⟩, ⟨138, false, (332319/500000)⟩, ⟨358, false, (46591/100000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨135, false, (163381/250000)⟩, ⟨145, true, (128821/1000000)⟩, ⟨489, true, (189639/500000)⟩, ⟨148, true, (10711/25000)⟩, ⟨458, true, (285863/1000000)⟩, ⟨138, false, (332319/500000)⟩, ⟨358, false, (46591/100000)⟩, ⟨349, true, (46087/100000)⟩, ⟨134, true, (73027/125000)⟩, ⟨345, true, (86619/250000)⟩, ⟨289, true, (450617/1000000)⟩, ⟨128, true, (89177/200000)⟩, ⟨259, true, (455809/1000000)⟩, ⟨125, true, (485373/1000000)⟩, ⟨124, true, (143317/200000)⟩, ⟨259, false, (352373/500000)⟩, ⟨245, false, (338369/500000)⟩, ⟨245, true, (210113/500000)⟩, ⟨49, true, (97869/200000)⟩, ⟨17, false, (279623/500000)⟩, ⟨14, true, (14859/31250)⟩, ⟨45, true, (92819/250000)⟩, ⟨34, true, (216537/500000)⟩, ⟨28, true, (58717/200000)⟩, ⟨25, true, (344813/1000000)⟩, ⟨24, true, (193891/500000)⟩, ⟨14, false, (372623/500000)⟩, ⟨24, false, (663979/1000000)⟩, ⟨178, true, (235577/1000000)⟩, ⟨689, true, (15627/62500)⟩, ⟨157, true, (18167/125000)⟩, ⟨156, true, (299373/1000000)⟩, ⟨234, true, (7889/62500)⟩, ⟨168, true, (2453/10000)⟩, ⟨357, true, (32349/250000)⟩, ⟨257, true, (190199/1000000)⟩, ⟨248, true, (7569/50000)⟩, ⟨356, true, (205967/1000000)⟩, ⟨18, true, (346303/1000000)⟩, ⟨17, true, (18093/62500)⟩, ⟨56, true, (158813/1000000)⟩, ⟨268, true, (21517/200000)⟩, ⟨389, true, (14041/62500)⟩, ⟨46, true, (74981/500000)⟩, ⟨15, true, (41493/200000)⟩, ⟨149, true, (841/8000)⟩, ⟨359, true, (4111/15625)⟩, ⟨478, true, (99863/1000000)⟩, ⟨247, true, (137027/1000000)⟩, ⟨189, true, (20143/200000)⟩, ⟨139, true, (116269/1000000)⟩, ⟨129, true, (25303/250000)⟩, ⟨138, true, (265921/1000000)⟩, ⟨246, true, (7241/50000)⟩, ⟨469, true, (468489/1000000)⟩, ⟨38, true, (3263/10000)⟩, ⟨249, true, (178213/250000)⟩, ⟨279, false, (125131/200000)⟩, ⟨127, false, (321317/500000)⟩, ⟨27, false, (547319/1000000)⟩, ⟨679, true, (13793/50000)⟩, ⟨267, true, (106373/1000000)⟩, ⟨127, true, (243279/500000)⟩, ⟨67, true, (117103/1000000)⟩, ⟨378, true, (34597/250000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨489, false, (162605945791/250000000000)⟩, ⟨148, false, (140674487293/200000000000)⟩, ⟨458, false, (99665423141/250000000000)⟩, ⟨349, false, (20550515423/25000000000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨345, false, (25532069711/50000000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨125, false, (413764206491/500000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨123, false, (81298053931/125000000000)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (101370544741/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 34, 35, 36, 37, 40, 41, 42, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 62, 63, 64, 69, 71, 74, 75, 76, 77, 82, 83, 84, 91, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [83, 95, 40, 104, 22, 32, 9], ⟨346, true, (49317/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [60, 62, 64, 105, 56, 97, 65], ⟨368, true, (73027/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [84, 43, 101, 106, 22, 16, 5], ⟨146, true, (243579/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [85, 44, 102, 107, 104, 51, 50], ⟨467, true, (50861/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [86, 45, 103, 108, 43, 66, 32], ⟨167, true, (144643/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [86, 4, 48, 107, 105, 55, 50], ⟨169, true, (98637/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [32, 93, 45, 107, 31, 20], ⟨247, true, (27563/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [33, 94, 46, 108, 30, 43, 18], ⟨278, true, (205877/1000000)⟩⟩]
def state42 : List Endpoint := [⟨278, true, (205877/1000000)⟩, ⟨247, true, (27563/200000)⟩, ⟨169, true, (98637/1000000)⟩, ⟨167, true, (144643/500000)⟩, ⟨467, true, (50861/500000)⟩, ⟨146, true, (243579/500000)⟩, ⟨368, true, (73027/500000)⟩, ⟨346, true, (49317/250000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [34, 95, 47, 109, 30, 16], ⟨347, true, (31737/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [35, 96, 48, 110, 64, 101, 61], ⟨378, true, (35923/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [89, 100, 104, 107, 45, 44, 40], ⟨567, true, (140369/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [89, 8, 105, 64, 89], ⟨126, false, (241991/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [90, 9, 106, 65, 24, 100, 97], ⟨569, true, (295233/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [91, 100, 75, 6, 25, 101, 98], ⟨579, true, (65803/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [91, 68, 107, 67, 119, 34, 114], ⟨16, true, (133607/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [91, 46, 109, 110, 47, 24, 23], ⟨346, true, (101223/500000)⟩⟩]
def state43 : List Endpoint := [⟨346, true, (101223/500000)⟩, ⟨16, true, (133607/1000000)⟩, ⟨579, true, (65803/500000)⟩, ⟨569, true, (295233/1000000)⟩, ⟨126, false, (241991/1000000)⟩, ⟨567, true, (140369/1000000)⟩, ⟨378, true, (35923/250000)⟩, ⟨347, true, (31737/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [31, 3, 109, 111, 33, 72], ⟨246, true, (149523/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [32, 4, 110, 112, 95, 18, 62], ⟨146, false, (122487/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,8, true⟩, [33, 5, 111, 113, 54, 22, 20], ⟨468, true, (249/1250)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,9, true⟩, [34, 6, 112, 114, 96, 107], ⟨469, false, (632509/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 0,1, false⟩, [78, 15, 81, 114, 85, 39], ⟨16, false, (327017/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,9, false⟩, [79, 16, 82, 115, 72, 78], ⟨269, false, (223697/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,4, false⟩, [79, 82, 115, 83, 49, 123, 40], ⟨46, false, (88843/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 1,8, false⟩, [80, 83, 116, 84, 98, 51, 72], ⟨168, false, (259333/500000)⟩⟩]
def state44 : List Endpoint := [⟨168, false, (259333/500000)⟩, ⟨46, false, (88843/250000)⟩, ⟨269, false, (223697/1000000)⟩, ⟨16, false, (327017/1000000)⟩, ⟨469, false, (632509/1000000)⟩, ⟨468, true, (249/1250)⟩, ⟨146, false, (122487/200000)⟩, ⟨246, true, (149523/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [97, 113, 58, 15, 127, 45], ⟨57, true, (18639/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [98, 114, 59, 16, 75, 70, 110], ⟨179, true, (10031/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,2, false⟩, [96, 110, 73, 115, 51, 50, 49], ⟨27, true, (328391/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,1, true⟩, [97, 111, 74, 116, 47, 71, 65], ⟨17, true, (302377/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,1, true⟩, [98, 112, 75, 117, 42, 41, 39], ⟨127, true, (20757/40000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,6, true⟩, [99, 113, 76, 118, 12, 124, 70], ⟨267, true, (27397/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [100, 114, 77, 119, 86, 42, 40], ⟨279, true, (513091/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [101, 115, 78, 120, 39, 122, 83], ⟨137, true, (396053/1000000)⟩⟩]
def state45 : List Endpoint := [⟨137, true, (396053/1000000)⟩, ⟨279, true, (513091/1000000)⟩, ⟨267, true, (27397/250000)⟩, ⟨127, true, (20757/40000)⟩, ⟨17, true, (302377/1000000)⟩, ⟨27, true, (328391/1000000)⟩, ⟨179, true, (10031/100000)⟩, ⟨57, true, (18639/100000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨137, true, (396053/1000000)⟩, ⟨279, true, (513091/1000000)⟩, ⟨267, true, (27397/250000)⟩, ⟨127, true, (20757/40000)⟩, ⟨17, true, (302377/1000000)⟩, ⟨27, true, (328391/1000000)⟩, ⟨179, true, (10031/100000)⟩, ⟨57, true, (18639/100000)⟩, ⟨168, false, (259333/500000)⟩, ⟨46, false, (88843/250000)⟩, ⟨269, false, (223697/1000000)⟩, ⟨16, false, (327017/1000000)⟩, ⟨469, false, (632509/1000000)⟩, ⟨468, true, (249/1250)⟩, ⟨146, false, (122487/200000)⟩, ⟨246, true, (149523/1000000)⟩, ⟨346, true, (101223/500000)⟩, ⟨16, true, (133607/1000000)⟩, ⟨579, true, (65803/500000)⟩, ⟨569, true, (295233/1000000)⟩, ⟨126, false, (241991/1000000)⟩, ⟨567, true, (140369/1000000)⟩, ⟨378, true, (35923/250000)⟩, ⟨278, true, (205877/1000000)⟩, ⟨169, true, (98637/1000000)⟩, ⟨467, true, (50861/500000)⟩, ⟨146, true, (243579/500000)⟩, ⟨368, true, (73027/500000)⟩, ⟨135, false, (163381/250000)⟩, ⟨148, true, (10711/25000)⟩, ⟨138, false, (332319/500000)⟩, ⟨358, false, (46591/100000)⟩, ⟨349, true, (46087/100000)⟩, ⟨134, true, (73027/125000)⟩, ⟨289, true, (450617/1000000)⟩, ⟨128, true, (89177/200000)⟩, ⟨124, true, (143317/200000)⟩, ⟨259, false, (352373/500000)⟩, ⟨245, false, (338369/500000)⟩, ⟨25, true, (344813/1000000)⟩, ⟨14, false, (372623/500000)⟩, ⟨178, true, (235577/1000000)⟩, ⟨689, true, (15627/62500)⟩, ⟨157, true, (18167/125000)⟩, ⟨156, true, (299373/1000000)⟩, ⟨168, true, (2453/10000)⟩, ⟨357, true, (32349/250000)⟩, ⟨257, true, (190199/1000000)⟩, ⟨248, true, (7569/50000)⟩, ⟨356, true, (205967/1000000)⟩, ⟨389, true, (14041/62500)⟩, ⟨46, true, (74981/500000)⟩, ⟨149, true, (841/8000)⟩, ⟨359, true, (4111/15625)⟩, ⟨478, true, (99863/1000000)⟩, ⟨189, true, (20143/200000)⟩, ⟨129, true, (25303/250000)⟩, ⟨469, true, (468489/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨489, false, (162605945791/250000000000)⟩, ⟨148, false, (140674487293/200000000000)⟩, ⟨458, false, (99665423141/250000000000)⟩, ⟨349, false, (20550515423/25000000000)⟩, ⟨134, false, (87092292907/100000000000)⟩, ⟨345, false, (25532069711/50000000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨123, false, (81298053931/125000000000)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 28, 29, 30, 32, 35, 37, 38, 39, 40, 42, 43, 46, 47, 48, 56, 58, 60, 61, 62, 63, 65, 66, 67, 68, 69, 74, 75, 77, 78, 79, 81, 83, 86, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129, 130, 131, 132, 133, 134, 136, 137] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [63, 75, 54, 80, 16, 49, 27], ⟨367, true, (174217/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,8, true⟩, [64, 76, 55, 81, 61, 32], ⟨378, false, (153311/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,9, true⟩, [65, 77, 56, 82, 34, 55, 52], ⟨379, true, (289391/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [66, 78, 57, 83, 29, 47, 48], ⟨167, true, (63053/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [67, 79, 58, 84, 61, 23, 46], ⟨679, true, (78079/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, false⟩, [19, 1, 30, 83, 45, 16], ⟨17, false, (139489/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [20, 2, 31, 84, 42, 21], ⟨247, true, (70863/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [21, 3, 32, 85, 77, 27], ⟨127, false, (15821/25000)⟩⟩]
def state46 : List Endpoint := [⟨127, false, (15821/25000)⟩, ⟨247, true, (70863/500000)⟩, ⟨17, false, (139489/250000)⟩, ⟨679, true, (78079/250000)⟩, ⟨167, true, (63053/200000)⟩, ⟨379, true, (289391/1000000)⟩, ⟨378, false, (153311/500000)⟩, ⟨367, true, (174217/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [22, 4, 33, 86, 77, 64, 18], ⟨279, false, (307309/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [23, 5, 34, 87, 42, 25], ⟨347, true, (3993/31250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, false⟩, [24, 6, 35, 88, 76, 92, 59], ⟨357, false, (58947/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, false⟩, [25, 7, 36, 89, 76, 92], ⟨137, false, (289947/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,8, true⟩, [26, 8, 37, 90, 41, 25], ⟨478, true, (10141/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [27, 9, 38, 91, 27], ⟨167, false, (417713/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 8,9, false⟩, [28, 10, 39, 92, 75, 69, 56], ⟨789, false, (6077/15625)⟩⟩, ⟨.polynomial 74, [108, 66, 30], ⟨24, true, (78497/200000)⟩⟩]
def state47 : List Endpoint := [⟨24, true, (78497/200000)⟩, ⟨789, false, (6077/15625)⟩, ⟨167, false, (417713/1000000)⟩, ⟨478, true, (10141/100000)⟩, ⟨137, false, (289947/500000)⟩, ⟨357, false, (58947/250000)⟩, ⟨347, true, (3993/31250)⟩, ⟨279, false, (307309/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 76, [108, 67, 32], ⟨34, true, (13919/31250)⟩⟩, ⟨.polynomial 77, [109, 34, 98], ⟨13, true, (319607/1000000)⟩⟩, ⟨.polynomial 79, [110, 107, 45], ⟨38, true, (166027/500000)⟩⟩, ⟨.polynomial 80, [110, 26, 99], ⟨45, true, (37239/100000)⟩⟩, ⟨.polynomial 0, [111, 24, 98], ⟨14, true, (488377/1000000)⟩⟩, ⟨.polynomial 81, [14, 68, 101], ⟨245, true, (16997/40000)⟩⟩, ⟨.polynomial 121, [15, 25, 100], ⟨124, true, (753651/1000000)⟩⟩, ⟨.polynomial 149, [16, 24, 100], ⟨249, true, (747817/1000000)⟩⟩]
def state48 : List Endpoint := [⟨249, true, (747817/1000000)⟩, ⟨124, true, (753651/1000000)⟩, ⟨245, true, (16997/40000)⟩, ⟨14, true, (488377/1000000)⟩, ⟨45, true, (37239/100000)⟩, ⟨38, true, (166027/500000)⟩, ⟨13, true, (319607/1000000)⟩, ⟨34, true, (13919/31250)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 82, [109, 108, 43], ⟨259, true, (481233/1000000)⟩⟩, ⟨.polynomial 84, [27, 109, 20], ⟨279, true, (64363/125000)⟩⟩, ⟨.polynomial 84, [17, 28, 110], ⟨679, false, (41203/100000)⟩⟩, ⟨.polynomial 85, [17, 73, 107], ⟨345, true, (87543/250000)⟩⟩, ⟨.polynomial 86, [18, 28, 106], ⟨134, true, (616829/1000000)⟩⟩, ⟨.polynomial 88, [109, 54, 50], ⟨456, true, (335091/1000000)⟩⟩, ⟨.polynomial 122, [108, 55, 26], ⟨146, true, (509987/1000000)⟩⟩, ⟨.polynomial 150, [109, 18, 72], ⟨148, true, (429987/1000000)⟩⟩]
def state49 : List Endpoint := [⟨148, true, (429987/1000000)⟩, ⟨146, true, (509987/1000000)⟩, ⟨456, true, (335091/1000000)⟩, ⟨134, true, (616829/1000000)⟩, ⟨345, true, (87543/250000)⟩, ⟨679, false, (41203/100000)⟩, ⟨279, true, (64363/125000)⟩, ⟨259, true, (481233/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨148, true, (429987/1000000)⟩, ⟨146, true, (509987/1000000)⟩, ⟨456, true, (335091/1000000)⟩, ⟨134, true, (616829/1000000)⟩, ⟨345, true, (87543/250000)⟩, ⟨679, false, (41203/100000)⟩, ⟨279, true, (64363/125000)⟩, ⟨259, true, (481233/1000000)⟩, ⟨249, true, (747817/1000000)⟩, ⟨124, true, (753651/1000000)⟩, ⟨245, true, (16997/40000)⟩, ⟨14, true, (488377/1000000)⟩, ⟨45, true, (37239/100000)⟩, ⟨38, true, (166027/500000)⟩, ⟨13, true, (319607/1000000)⟩, ⟨34, true, (13919/31250)⟩, ⟨24, true, (78497/200000)⟩, ⟨789, false, (6077/15625)⟩, ⟨167, false, (417713/1000000)⟩, ⟨137, false, (289947/500000)⟩, ⟨357, false, (58947/250000)⟩, ⟨279, false, (307309/500000)⟩, ⟨127, false, (15821/25000)⟩, ⟨17, false, (139489/250000)⟩, ⟨679, true, (78079/250000)⟩, ⟨167, true, (63053/200000)⟩, ⟨379, true, (289391/1000000)⟩, ⟨378, false, (153311/500000)⟩, ⟨367, true, (174217/1000000)⟩, ⟨137, true, (396053/1000000)⟩, ⟨267, true, (27397/250000)⟩, ⟨127, true, (20757/40000)⟩, ⟨27, true, (328391/1000000)⟩, ⟨179, true, (10031/100000)⟩, ⟨168, false, (259333/500000)⟩, ⟨46, false, (88843/250000)⟩, ⟨469, false, (632509/1000000)⟩, ⟨146, false, (122487/200000)⟩, ⟨346, true, (101223/500000)⟩, ⟨16, true, (133607/1000000)⟩, ⟨579, true, (65803/500000)⟩, ⟨378, true, (35923/250000)⟩, ⟨278, true, (205877/1000000)⟩, ⟨169, true, (98637/1000000)⟩, ⟨467, true, (50861/500000)⟩, ⟨135, false, (163381/250000)⟩, ⟨138, false, (332319/500000)⟩, ⟨289, true, (450617/1000000)⟩, ⟨128, true, (89177/200000)⟩, ⟨259, false, (352373/500000)⟩, ⟨245, false, (338369/500000)⟩, ⟨25, true, (344813/1000000)⟩, ⟨14, false, (372623/500000)⟩, ⟨178, true, (235577/1000000)⟩, ⟨157, true, (18167/125000)⟩, ⟨168, true, (2453/10000)⟩, ⟨248, true, (7569/50000)⟩, ⟨149, true, (841/8000)⟩, ⟨129, true, (25303/250000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨489, false, (162605945791/250000000000)⟩, ⟨148, false, (140674487293/200000000000)⟩, ⟨458, false, (99665423141/250000000000)⟩, ⟨349, false, (20550515423/25000000000)⟩, ⟨345, false, (25532069711/50000000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨123, false, (81298053931/125000000000)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 26, 27, 28, 29, 30, 31, 32, 34, 35, 37, 38, 40, 41, 44, 46, 48, 49, 50, 54, 55, 56, 57, 60, 62, 66, 67, 69, 70, 71, 72, 73, 75, 77, 80, 84, 88, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 89, [44, 77, 24], ⟨469, true, (253519/500000)⟩⟩, ⟨.polynomial 151, [95, 7, 33, 59, 23], ⟨29, true, (128189/1000000)⟩⟩, ⟨.polynomial 3, [90, 58, 88, 11, 70], ⟨234, true, (5363/40000)⟩⟩, ⟨.polynomial 4, [13, 87, 11, 88, 52], ⟨246, true, (154757/1000000)⟩⟩, ⟨.polynomial 152, [13, 88, 0, 62, 73], ⟨126, true, (48947/500000)⟩⟩, ⟨.polynomial 153, [15, 62, 14, 84, 74], ⟨145, true, (2047/15625)⟩⟩, ⟨.polynomial 154, [9, 50, 44, 84, 43], ⟨347, true, (133193/1000000)⟩⟩, ⟨.polynomial 21, [101, 64, 97, 16, 59], ⟨129, true, (107167/1000000)⟩⟩]
def state50 : List Endpoint := [⟨129, true, (107167/1000000)⟩, ⟨347, true, (133193/1000000)⟩, ⟨145, true, (2047/15625)⟩, ⟨126, true, (48947/500000)⟩, ⟨246, true, (154757/1000000)⟩, ⟨234, true, (5363/40000)⟩, ⟨29, true, (128189/1000000)⟩, ⟨469, true, (253519/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 124, [22, 41, 98, 37, 31], ⟨139, true, (123473/1000000)⟩⟩, ⟨.polynomial 125, [64, 42, 52, 62, 27], ⟨189, true, (57267/500000)⟩⟩, ⟨.polynomial 155, [5, 54, 40, 11, 28], ⟨246, true, (31527/200000)⟩⟩, ⟨.polynomial 156, [0, 54, 95, 12, 47], ⟨126, true, (99567/1000000)⟩⟩, ⟨.polynomial 127, [43, 56, 42, 90, 30], ⟨247, true, (9423/62500)⟩⟩, ⟨.polynomial 157, [0, 46, 19, 91, 35], ⟨479, true, (49783/500000)⟩⟩, ⟨.polynomial 158, [44, 0, 20, 58, 19], ⟨247, true, (153601/1000000)⟩⟩, ⟨.polynomial 159, [57, 55, 21, 90, 32], ⟨257, true, (48197/250000)⟩⟩]
def state51 : List Endpoint := [⟨257, true, (48197/250000)⟩, ⟨247, true, (153601/1000000)⟩, ⟨479, true, (49783/500000)⟩, ⟨247, true, (9423/62500)⟩, ⟨126, true, (99567/1000000)⟩, ⟨246, true, (31527/200000)⟩, ⟨189, true, (57267/500000)⟩, ⟨139, true, (123473/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 128, [9, 91, 57, 96, 36], ⟨478, true, (109209/1000000)⟩⟩, ⟨.polynomial 160, [46, 61, 45, 95, 35], ⟨347, true, (27047/200000)⟩⟩, ⟨.polynomial 161, [47, 93, 59, 72, 38], ⟨178, true, (244781/1000000)⟩⟩, ⟨.polynomial 26, [27, 95, 11, 98, 68], ⟨149, true, (4513/40000)⟩⟩, ⟨.polynomial 162, [5, 110, 6, 114, 26, 31, 89], ⟨17, true, (6279/20000)⟩⟩, ⟨.polynomial 131, [24, 110, 21, 113, 104, 60, 56], ⟨138, true, (308913/1000000)⟩⟩, ⟨.polynomial 131, [25, 111, 22, 114, 105, 61, 68], ⟨46, true, (165171/1000000)⟩⟩, ⟨.polynomial 163, [27, 11, 17, 110, 26, 108, 68], ⟨246, true, (159771/1000000)⟩⟩]
def state52 : List Endpoint := [⟨246, true, (159771/1000000)⟩, ⟨46, true, (165171/1000000)⟩, ⟨138, true, (308913/1000000)⟩, ⟨17, true, (6279/20000)⟩, ⟨149, true, (4513/40000)⟩, ⟨178, true, (244781/1000000)⟩, ⟨347, true, (27047/200000)⟩, ⟨478, true, (109209/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 164, [5, 111, 65, 12, 2, 54, 43], ⟨268, true, (61153/500000)⟩⟩, ⟨.polynomial 165, [101, 10, 5, 9, 104, 56, 46], ⟨145, true, (2143/15625)⟩⟩, ⟨.polynomial 132, [38, 110, 28, 24, 3, 33, 95], ⟨56, true, (11207/62500)⟩⟩, ⟨.polynomial 101, [1, 111, 28, 34, 29, 19, 96], ⟨156, true, (20983/62500)⟩⟩, ⟨.polynomial 133, [61, 115, 34, 109, 20, 56, 50], ⟨369, true, (14989/125000)⟩⟩, ⟨.polynomial 166, [80, 107, 13, 40, 61, 3, 99], ⟨57, true, (195957/1000000)⟩⟩, ⟨.polynomial 40, [27, 2, 33, 115, 118, 32, 100], ⟨356, true, (224113/1000000)⟩⟩, ⟨.polynomial 105, [46, 106, 114, 1, 44, 111, 51], ⟨48, true, (383937/1000000)⟩⟩]
def state53 : List Endpoint := [⟨48, true, (383937/1000000)⟩, ⟨356, true, (224113/1000000)⟩, ⟨57, true, (195957/1000000)⟩, ⟨369, true, (14989/125000)⟩, ⟨156, true, (20983/62500)⟩, ⟨56, true, (11207/62500)⟩, ⟨145, true, (2143/15625)⟩, ⟨268, true, (61153/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨48, true, (383937/1000000)⟩, ⟨356, true, (224113/1000000)⟩, ⟨369, true, (14989/125000)⟩, ⟨56, true, (11207/62500)⟩, ⟨145, true, (2143/15625)⟩, ⟨268, true, (61153/500000)⟩, ⟨246, true, (159771/1000000)⟩, ⟨46, true, (165171/1000000)⟩, ⟨138, true, (308913/1000000)⟩, ⟨17, true, (6279/20000)⟩, ⟨149, true, (4513/40000)⟩, ⟨347, true, (27047/200000)⟩, ⟨478, true, (109209/1000000)⟩, ⟨257, true, (48197/250000)⟩, ⟨247, true, (153601/1000000)⟩, ⟨479, true, (49783/500000)⟩, ⟨126, true, (99567/1000000)⟩, ⟨189, true, (57267/500000)⟩, ⟨139, true, (123473/1000000)⟩, ⟨129, true, (107167/1000000)⟩, ⟨234, true, (5363/40000)⟩, ⟨469, true, (253519/500000)⟩, ⟨146, true, (509987/1000000)⟩, ⟨134, true, (616829/1000000)⟩, ⟨279, true, (64363/125000)⟩, ⟨259, true, (481233/1000000)⟩, ⟨249, true, (747817/1000000)⟩, ⟨124, true, (753651/1000000)⟩, ⟨245, true, (16997/40000)⟩, ⟨14, true, (488377/1000000)⟩, ⟨38, true, (166027/500000)⟩, ⟨24, true, (78497/200000)⟩, ⟨137, false, (289947/500000)⟩, ⟨357, false, (58947/250000)⟩, ⟨679, true, (78079/250000)⟩, ⟨167, true, (63053/200000)⟩, ⟨379, true, (289391/1000000)⟩, ⟨378, false, (153311/500000)⟩, ⟨137, true, (396053/1000000)⟩, ⟨267, true, (27397/250000)⟩, ⟨127, true, (20757/40000)⟩, ⟨179, true, (10031/100000)⟩, ⟨168, false, (259333/500000)⟩, ⟨16, true, (133607/1000000)⟩, ⟨579, true, (65803/500000)⟩, ⟨378, true, (35923/250000)⟩, ⟨278, true, (205877/1000000)⟩, ⟨169, true, (98637/1000000)⟩, ⟨467, true, (50861/500000)⟩, ⟨289, true, (450617/1000000)⟩, ⟨128, true, (89177/200000)⟩, ⟨245, false, (338369/500000)⟩, ⟨157, true, (18167/125000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨489, false, (162605945791/250000000000)⟩, ⟨148, false, (140674487293/200000000000)⟩, ⟨458, false, (99665423141/250000000000)⟩, ⟨349, false, (20550515423/25000000000)⟩, ⟨345, false, (25532069711/50000000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨123, false, (81298053931/125000000000)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 22, 23, 24, 29, 31, 33, 35, 38, 39, 40, 41, 42, 43, 45, 48, 51, 52, 56, 57, 58, 59, 61, 62, 63, 65, 66, 71, 72, 73, 74, 75, 76, 79, 80, 82, 86, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 106, [20, 69, 76, 13, 79, 73, 33], ⟨248, true, (165603/1000000)⟩⟩, ⟨.polynomial 107, [28, 70, 51, 74, 0, 53, 58], ⟨257, true, (9641/50000)⟩⟩, ⟨.polynomial 108, [29, 46, 12, 0, 21, 75, 65], ⟨157, true, (149441/1000000)⟩⟩, ⟨.polynomial 41, [2, 47, 52, 76, 29, 72, 59], ⟨257, true, (3201/15625)⟩⟩, ⟨.polynomial 109, [27, 73, 12, 77, 80, 1, 61], ⟨357, true, (1777/12500)⟩⟩, ⟨.polynomial 136, [27, 30, 21, 77, 11, 75, 69], ⟨569, true, (30841/100000)⟩⟩, ⟨.polynomial 110, [82, 49, 6, 80, 36, 28, 73], ⟨168, true, (265529/1000000)⟩⟩, ⟨.polynomial 137, [83, 23, 6, 81, 86, 29, 49], ⟨234, true, (13899/100000)⟩⟩]
def state54 : List Endpoint := [⟨234, true, (13899/100000)⟩, ⟨168, true, (265529/1000000)⟩, ⟨569, true, (30841/100000)⟩, ⟨357, true, (1777/12500)⟩, ⟨257, true, (3201/15625)⟩, ⟨157, true, (149441/1000000)⟩, ⟨257, true, (9641/50000)⟩, ⟨248, true, (165603/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 111, [36, 55, 80, 24, 33, 30, 71], ⟨156, true, (33859/100000)⟩⟩, ⟨.polynomial 112, [37, 50, 81, 49, 34, 80, 72], ⟨157, true, (154843/1000000)⟩⟩, ⟨.polynomial 138, [41, 57, 39, 87, 96, 31, 74], ⟨69, true, (150219/1000000)⟩⟩, ⟨.polynomial 113, [87, 0, 11, 13, 41, 32, 78], ⟨689, true, (55767/200000)⟩⟩, ⟨.polynomial 48, [84, 58, 37, 24, 38, 81, 63], ⟨789, true, (208719/1000000)⟩⟩, ⟨.polynomial 49, [17, 58, 88, 25, 36, 82, 73], ⟨178, true, (255513/1000000)⟩⟩, ⟨.polynomial 139, [67, 43, 78], ⟨24, false, (19831/31250)⟩⟩, ⟨.polynomial 139, [46, 68, 79], ⟨14, false, (182621/250000)⟩⟩]
def state55 : List Endpoint := [⟨14, false, (182621/250000)⟩, ⟨24, false, (19831/31250)⟩, ⟨178, true, (255513/1000000)⟩, ⟨789, true, (208719/1000000)⟩, ⟨689, true, (55767/200000)⟩, ⟨69, true, (150219/1000000)⟩, ⟨157, true, (154843/1000000)⟩, ⟨156, true, (33859/100000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 51, [101, 23, 22], ⟨24, true, (208971/500000)⟩⟩, ⟨.polynomial 140, [102, 20, 95], ⟨25, true, (5708/15625)⟩⟩, ⟨.polynomial 115, [103, 99, 23], ⟨28, true, (154153/500000)⟩⟩, ⟨.polynomial 141, [49, 19, 74], ⟨34, true, (466991/1000000)⟩⟩, ⟨.polynomial 54, [103, 29, 91], ⟨14, true, (9999/20000)⟩⟩, ⟨.polynomial 54, [5, 104, 92], ⟨17, false, (136121/250000)⟩⟩, ⟨.polynomial 56, [102, 99, 24], ⟨239, true, (38239/125000)⟩⟩, ⟨.polynomial 57, [37, 19, 96], ⟨245, true, (90293/200000)⟩⟩]
def state56 : List Endpoint := [⟨245, true, (90293/200000)⟩, ⟨239, true, (38239/125000)⟩, ⟨17, false, (136121/250000)⟩, ⟨14, true, (9999/20000)⟩, ⟨34, true, (466991/1000000)⟩, ⟨28, true, (154153/500000)⟩, ⟨25, true, (5708/15625)⟩, ⟨24, true, (208971/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 116, [87, 49, 78], ⟨245, false, (643739/1000000)⟩⟩, ⟨.polynomial 116, [1, 88, 79], ⟨259, false, (673507/1000000)⟩⟩, ⟨.polynomial 167, [32, 42, 48], ⟨124, true, (30773/40000)⟩⟩, ⟨.polynomial 142, [91, 41, 98], ⟨127, false, (78421/125000)⟩⟩, ⟨.polynomial 168, [42, 52, 43], ⟨249, true, (768071/1000000)⟩⟩, ⟨.polynomial 168, [43, 92, 53], ⟨479, false, (207467/1000000)⟩⟩, ⟨.polynomial 117, [108, 46, 21], ⟨125, true, (531157/1000000)⟩⟩, ⟨.polynomial 58, [109, 108, 25], ⟨259, true, (49441/100000)⟩⟩]
def state57 : List Endpoint := [⟨259, true, (49441/100000)⟩, ⟨125, true, (531157/1000000)⟩, ⟨479, false, (207467/1000000)⟩, ⟨249, true, (768071/1000000)⟩, ⟨127, false, (78421/125000)⟩, ⟨124, true, (30773/40000)⟩, ⟨259, false, (673507/1000000)⟩, ⟨245, false, (643739/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨259, true, (49441/100000)⟩, ⟨125, true, (531157/1000000)⟩, ⟨479, false, (207467/1000000)⟩, ⟨249, true, (768071/1000000)⟩, ⟨127, false, (78421/125000)⟩, ⟨124, true, (30773/40000)⟩, ⟨259, false, (673507/1000000)⟩, ⟨245, false, (643739/1000000)⟩, ⟨245, true, (90293/200000)⟩, ⟨239, true, (38239/125000)⟩, ⟨17, false, (136121/250000)⟩, ⟨14, true, (9999/20000)⟩, ⟨34, true, (466991/1000000)⟩, ⟨28, true, (154153/500000)⟩, ⟨25, true, (5708/15625)⟩, ⟨24, true, (208971/500000)⟩, ⟨14, false, (182621/250000)⟩, ⟨24, false, (19831/31250)⟩, ⟨178, true, (255513/1000000)⟩, ⟨789, true, (208719/1000000)⟩, ⟨689, true, (55767/200000)⟩, ⟨157, true, (154843/1000000)⟩, ⟨156, true, (33859/100000)⟩, ⟨234, true, (13899/100000)⟩, ⟨168, true, (265529/1000000)⟩, ⟨357, true, (1777/12500)⟩, ⟨257, true, (3201/15625)⟩, ⟨248, true, (165603/1000000)⟩, ⟨356, true, (224113/1000000)⟩, ⟨369, true, (14989/125000)⟩, ⟨56, true, (11207/62500)⟩, ⟨268, true, (61153/500000)⟩, ⟨246, true, (159771/1000000)⟩, ⟨46, true, (165171/1000000)⟩, ⟨138, true, (308913/1000000)⟩, ⟨17, true, (6279/20000)⟩, ⟨149, true, (4513/40000)⟩, ⟨347, true, (27047/200000)⟩, ⟨478, true, (109209/1000000)⟩, ⟨247, true, (153601/1000000)⟩, ⟨479, true, (49783/500000)⟩, ⟨126, true, (99567/1000000)⟩, ⟨189, true, (57267/500000)⟩, ⟨139, true, (123473/1000000)⟩, ⟨129, true, (107167/1000000)⟩, ⟨279, true, (64363/125000)⟩, ⟨38, true, (166027/500000)⟩, ⟨137, false, (289947/500000)⟩, ⟨679, true, (78079/250000)⟩, ⟨167, true, (63053/200000)⟩, ⟨379, true, (289391/1000000)⟩, ⟨378, false, (153311/500000)⟩, ⟨137, true, (396053/1000000)⟩, ⟨267, true, (27397/250000)⟩, ⟨467, true, (50861/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨489, false, (162605945791/250000000000)⟩, ⟨148, false, (140674487293/200000000000)⟩, ⟨458, false, (99665423141/250000000000)⟩, ⟨349, false, (20550515423/25000000000)⟩, ⟨345, false, (25532069711/50000000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨123, false, (81298053931/125000000000)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 28, 31, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 56, 62, 64, 66, 67, 68, 69, 70, 71, 80, 85, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 59, [41, 53, 49], ⟨127, true, (26221/50000)⟩⟩, ⟨.polynomial 60, [42, 32, 25], ⟨128, true, (243701/500000)⟩⟩, ⟨.polynomial 118, [33, 78, 22], ⟨289, true, (494141/1000000)⟩⟩, ⟨.polynomial 61, [40, 28, 75], ⟨345, true, (74079/200000)⟩⟩, ⟨.polynomial 62, [41, 56, 74], ⟨134, true, (19509/31250)⟩⟩, ⟨.polynomial 63, [42, 55, 45], ⟨349, true, (16381/31250)⟩⟩, ⟨.polynomial 144, [53, 57, 24], ⟨138, false, (631003/1000000)⟩⟩, ⟨.polynomial 146, [79, 45, 75], ⟨458, true, (295209/1000000)⟩⟩]
def state58 : List Endpoint := [⟨458, true, (295209/1000000)⟩, ⟨138, false, (631003/1000000)⟩, ⟨349, true, (16381/31250)⟩, ⟨134, true, (19509/31250)⟩, ⟨345, true, (74079/200000)⟩, ⟨289, true, (494141/1000000)⟩, ⟨128, true, (243701/500000)⟩, ⟨127, true, (26221/50000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 64, [78, 46, 26], ⟨148, true, (228861/500000)⟩⟩, ⟨.polynomial 169, [63, 49, 57], ⟨469, true, (128401/250000)⟩⟩, ⟨.polynomial 65, [48, 50, 29], ⟨489, true, (208747/500000)⟩⟩, ⟨.polynomial 148, [7], ⟨135, false, (125921/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [29, 44, 45, 96, 58, 90, 87], ⟨368, true, (76593/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [80, 44, 93, 97, 24, 18, 4], ⟨146, true, (520651/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [81, 45, 94, 98, 96, 53, 52], ⟨467, true, (21233/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [81, 2, 95, 98, 96, 58, 57], ⟨169, true, (101547/1000000)⟩⟩]
def state59 : List Endpoint := [⟨169, true, (101547/1000000)⟩, ⟨467, true, (21233/200000)⟩, ⟨146, true, (520651/1000000)⟩, ⟨368, true, (76593/500000)⟩, ⟨135, false, (125921/200000)⟩, ⟨489, true, (208747/500000)⟩, ⟨469, true, (128401/250000)⟩, ⟨148, true, (228861/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [32, 86, 51, 98, 29, 43, 14], ⟨278, true, (11237/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [33, 87, 52, 99, 29, 12], ⟨347, true, (138933/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [34, 88, 53, 100, 64, 93, 52], ⟨378, true, (150923/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,7, true⟩, [84, 92, 60, 98, 45, 44, 40], ⟨567, true, (152939/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [84, 6, 61, 52, 84], ⟨126, false, (193547/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [85, 7, 62, 53, 84, 65], ⟨269, false, (109/625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [86, 8, 63, 54, 22, 93, 91], ⟨569, true, (83033/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [87, 93, 22, 62, 86, 67], ⟨279, false, (152493/250000)⟩⟩]
def state60 : List Endpoint := [⟨279, false, (152493/250000)⟩, ⟨569, true, (83033/250000)⟩, ⟨269, false, (109/625)⟩, ⟨126, false, (193547/1000000)⟩, ⟨567, true, (152939/1000000)⟩, ⟨378, true, (150923/1000000)⟩, ⟨347, true, (138933/1000000)⟩, ⟨278, true, (11237/50000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [88, 94, 23, 63, 27, 60], ⟨479, true, (2539/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [89, 95, 24, 64, 25, 96, 94], ⟨579, true, (67857/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [89, 16, 102, 58, 111, 37, 107], ⟨16, true, (34051/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [90, 17, 103, 59, 32, 71], ⟨126, true, (12653/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,1, true⟩, [91, 3, 73, 67, 92, 64], ⟨147, false, (187209/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [35, 6, 105, 106, 37, 32], ⟨246, true, (168397/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 3,4, false⟩, [36, 7, 106, 107, 53, 26, 24], ⟨346, true, (224133/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,8, true⟩, [37, 8, 107, 108, 58, 23, 20], ⟨468, true, (218281/1000000)⟩⟩]
def state61 : List Endpoint := [⟨468, true, (218281/1000000)⟩, ⟨346, true, (224133/1000000)⟩, ⟨246, true, (168397/1000000)⟩, ⟨147, false, (187209/1000000)⟩, ⟨126, true, (12653/125000)⟩, ⟨16, true, (34051/250000)⟩, ⟨579, true, (67857/500000)⟩, ⟨479, true, (2539/25000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 0,1, false⟩, [36, 81, 85, 4, 87, 42], ⟨16, false, (37611/125000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [9, 81, 109, 86, 16, 30], ⟨268, true, (61521/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [10, 82, 110, 87, 98, 5, 70], ⟨146, false, (295987/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [11, 83, 111, 88, 98, 37], ⟨469, false, (61667/100000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 1,8, false⟩, [12, 84, 112, 89, 98, 54, 78], ⟨168, false, (499993/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [97, 109, 62, 19, 80, 73, 106], ⟨179, true, (104069/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,2, false⟩, [96, 106, 76, 110, 53, 52, 51], ⟨27, true, (174749/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,6, false⟩, [97, 107, 77, 111, 72, 69, 119], ⟨67, true, (3337/25000)⟩⟩]
def state62 : List Endpoint := [⟨67, true, (3337/25000)⟩, ⟨27, true, (174749/500000)⟩, ⟨179, true, (104069/1000000)⟩, ⟨168, false, (499993/1000000)⟩, ⟨469, false, (61667/100000)⟩, ⟨146, false, (295987/500000)⟩, ⟨268, true, (61521/500000)⟩, ⟨16, false, (37611/125000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨67, true, (3337/25000)⟩, ⟨27, true, (174749/500000)⟩, ⟨179, true, (104069/1000000)⟩, ⟨168, false, (499993/1000000)⟩, ⟨469, false, (61667/100000)⟩, ⟨146, false, (295987/500000)⟩, ⟨268, true, (61521/500000)⟩, ⟨16, false, (37611/125000)⟩, ⟨468, true, (218281/1000000)⟩, ⟨346, true, (224133/1000000)⟩, ⟨246, true, (168397/1000000)⟩, ⟨126, true, (12653/125000)⟩, ⟨16, true, (34051/250000)⟩, ⟨579, true, (67857/500000)⟩, ⟨479, true, (2539/25000)⟩, ⟨569, true, (83033/250000)⟩, ⟨269, false, (109/625)⟩, ⟨126, false, (193547/1000000)⟩, ⟨567, true, (152939/1000000)⟩, ⟨378, true, (150923/1000000)⟩, ⟨169, true, (101547/1000000)⟩, ⟨467, true, (21233/200000)⟩, ⟨146, true, (520651/1000000)⟩, ⟨368, true, (76593/500000)⟩, ⟨135, false, (125921/200000)⟩, ⟨469, true, (128401/250000)⟩, ⟨148, true, (228861/500000)⟩, ⟨138, false, (631003/1000000)⟩, ⟨134, true, (19509/31250)⟩, ⟨289, true, (494141/1000000)⟩, ⟨128, true, (243701/500000)⟩, ⟨259, true, (49441/100000)⟩, ⟨125, true, (531157/1000000)⟩, ⟨249, true, (768071/1000000)⟩, ⟨124, true, (30773/40000)⟩, ⟨245, false, (643739/1000000)⟩, ⟨239, true, (38239/125000)⟩, ⟨14, false, (182621/250000)⟩, ⟨24, false, (19831/31250)⟩, ⟨178, true, (255513/1000000)⟩, ⟨789, true, (208719/1000000)⟩, ⟨689, true, (55767/200000)⟩, ⟨157, true, (154843/1000000)⟩, ⟨156, true, (33859/100000)⟩, ⟨234, true, (13899/100000)⟩, ⟨168, true, (265529/1000000)⟩, ⟨357, true, (1777/12500)⟩, ⟨257, true, (3201/15625)⟩, ⟨248, true, (165603/1000000)⟩, ⟨356, true, (224113/1000000)⟩, ⟨369, true, (14989/125000)⟩, ⟨46, true, (165171/1000000)⟩, ⟨138, true, (308913/1000000)⟩, ⟨149, true, (4513/40000)⟩, ⟨478, true, (109209/1000000)⟩, ⟨189, true, (57267/500000)⟩, ⟨139, true, (123473/1000000)⟩, ⟨129, true, (107167/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨489, false, (162605945791/250000000000)⟩, ⟨148, false, (140674487293/200000000000)⟩, ⟨458, false, (99665423141/250000000000)⟩, ⟨349, false, (20550515423/25000000000)⟩, ⟨345, false, (25532069711/50000000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 30, 31, 33, 35, 37, 38, 40, 41, 43, 45, 47, 49, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 73, 74, 76, 78, 82, 83, 84, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 2,1, true⟩, [61, 69, 54, 73, 34, 32, 30], ⟨127, true, (113031/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,6, true⟩, [62, 70, 55, 74, 11, 79, 7], ⟨267, true, (29399/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [63, 71, 56, 75, 35, 33, 31], ⟨279, true, (558117/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [64, 72, 57, 76, 31, 78, 55], ⟨137, true, (53977/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,6, true⟩, [65, 73, 58, 77, 13, 53, 27], ⟨367, true, (94583/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [66, 74, 59, 78, 27, 48, 50], ⟨167, true, (172529/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [67, 75, 60, 79, 31, 21, 47], ⟨679, true, (174101/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, false⟩, [12, 1, 28, 78, 44, 14], ⟨17, false, (531989/1000000)⟩⟩]
def state63 : List Endpoint := [⟨17, false, (531989/1000000)⟩, ⟨679, true, (174101/500000)⟩, ⟨167, true, (172529/500000)⟩, ⟨367, true, (94583/500000)⟩, ⟨137, true, (53977/125000)⟩, ⟨279, true, (558117/1000000)⟩, ⟨267, true, (29399/250000)⟩, ⟨127, true, (113031/200000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [13, 2, 29, 79, 42, 18], ⟨247, true, (82213/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,5, false⟩, [14, 3, 30, 80, 44, 41, 87], ⟨257, false, (31729/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, false⟩, [15, 4, 31, 81, 77, 27], ⟨127, false, (19073/31250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [16, 5, 32, 82, 77, 68, 27], ⟨279, false, (294719/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [17, 6, 33, 83, 40, 21], ⟨347, true, (147171/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, false⟩, [18, 7, 34, 84, 76, 88, 62], ⟨357, false, (43187/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,9, false⟩, [19, 8, 35, 85, 76, 70, 64], ⟨379, false, (504477/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,8, true⟩, [20, 9, 36, 86, 41, 23], ⟨478, true, (5819/50000)⟩⟩]
def state64 : List Endpoint := [⟨478, true, (5819/50000)⟩, ⟨379, false, (504477/1000000)⟩, ⟨357, false, (43187/200000)⟩, ⟨347, true, (147171/1000000)⟩, ⟨279, false, (294719/500000)⟩, ⟨127, false, (19073/31250)⟩, ⟨257, false, (31729/100000)⟩, ⟨247, true, (82213/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 1,8, true⟩, [21, 10, 37, 87, 76, 61], ⟨178, false, (212507/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 8,9, false⟩, [22, 11, 38, 88, 76, 72, 58], ⟨789, false, (22953/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [22, 11, 32, 39, 62, 98, 54], ⟨237, true, (77811/500000)⟩⟩, ⟨.polynomial 74, [104, 70, 29], ⟨24, true, (53321/125000)⟩⟩, ⟨.polynomial 76, [104, 71, 29], ⟨34, true, (7536/15625)⟩⟩, ⟨.polynomial 77, [105, 33, 95], ⟨13, true, (80551/250000)⟩⟩, ⟨.polynomial 170, [102, 33, 96], ⟨123, true, (35903/125000)⟩⟩, ⟨.polynomial 81, [14, 70, 96], ⟨245, true, (46229/100000)⟩⟩]
def state65 : List Endpoint := [⟨245, true, (46229/100000)⟩, ⟨123, true, (35903/125000)⟩, ⟨13, true, (80551/250000)⟩, ⟨34, true, (7536/15625)⟩, ⟨24, true, (53321/125000)⟩, ⟨237, true, (77811/500000)⟩, ⟨789, false, (22953/62500)⟩, ⟨178, false, (212507/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 121, [15, 23, 95], ⟨124, true, (822581/1000000)⟩⟩, ⟨.polynomial 121, [92, 24, 96], ⟨247, false, (107907/500000)⟩⟩, ⟨.polynomial 171, [92, 36, 103], ⟨469, false, (24583/40000)⟩⟩, ⟨.polynomial 149, [18, 24, 41], ⟨249, true, (824103/1000000)⟩⟩, ⟨.polynomial 82, [106, 105, 43], ⟨259, true, (129533/250000)⟩⟩, ⟨.polynomial 83, [18, 40, 27], ⟨167, false, (97879/250000)⟩⟩, ⟨.polynomial 84, [28, 107, 23], ⟨279, true, (279399/500000)⟩⟩, ⟨.polynomial 84, [19, 108, 24], ⟨267, false, (37059/250000)⟩⟩]
def state66 : List Endpoint := [⟨267, false, (37059/250000)⟩, ⟨279, true, (279399/500000)⟩, ⟨167, false, (97879/250000)⟩, ⟨259, true, (129533/250000)⟩, ⟨249, true, (824103/1000000)⟩, ⟨469, false, (24583/40000)⟩, ⟨247, false, (107907/500000)⟩, ⟨124, true, (822581/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨267, false, (37059/250000)⟩, ⟨279, true, (279399/500000)⟩, ⟨167, false, (97879/250000)⟩, ⟨259, true, (129533/250000)⟩, ⟨249, true, (824103/1000000)⟩, ⟨469, false, (24583/40000)⟩, ⟨247, false, (107907/500000)⟩, ⟨124, true, (822581/1000000)⟩, ⟨245, true, (46229/100000)⟩, ⟨123, true, (35903/125000)⟩, ⟨13, true, (80551/250000)⟩, ⟨34, true, (7536/15625)⟩, ⟨24, true, (53321/125000)⟩, ⟨237, true, (77811/500000)⟩, ⟨789, false, (22953/62500)⟩, ⟨178, false, (212507/500000)⟩, ⟨478, true, (5819/50000)⟩, ⟨379, false, (504477/1000000)⟩, ⟨357, false, (43187/200000)⟩, ⟨347, true, (147171/1000000)⟩, ⟨279, false, (294719/500000)⟩, ⟨127, false, (19073/31250)⟩, ⟨257, false, (31729/100000)⟩, ⟨17, false, (531989/1000000)⟩, ⟨679, true, (174101/500000)⟩, ⟨167, true, (172529/500000)⟩, ⟨367, true, (94583/500000)⟩, ⟨137, true, (53977/125000)⟩, ⟨267, true, (29399/250000)⟩, ⟨127, true, (113031/200000)⟩, ⟨67, true, (3337/25000)⟩, ⟨27, true, (174749/500000)⟩, ⟨179, true, (104069/1000000)⟩, ⟨168, false, (499993/1000000)⟩, ⟨146, false, (295987/500000)⟩, ⟨268, true, (61521/500000)⟩, ⟨468, true, (218281/1000000)⟩, ⟨579, true, (67857/500000)⟩, ⟨479, true, (2539/25000)⟩, ⟨567, true, (152939/1000000)⟩, ⟨378, true, (150923/1000000)⟩, ⟨169, true, (101547/1000000)⟩, ⟨467, true, (21233/200000)⟩, ⟨135, false, (125921/200000)⟩, ⟨138, false, (631003/1000000)⟩, ⟨245, false, (643739/1000000)⟩, ⟨239, true, (38239/125000)⟩, ⟨14, false, (182621/250000)⟩, ⟨24, false, (19831/31250)⟩, ⟨178, true, (255513/1000000)⟩, ⟨789, true, (208719/1000000)⟩, ⟨689, true, (55767/200000)⟩, ⟨157, true, (154843/1000000)⟩, ⟨168, true, (265529/1000000)⟩, ⟨357, true, (1777/12500)⟩, ⟨248, true, (165603/1000000)⟩, ⟨46, true, (165171/1000000)⟩, ⟨149, true, (4513/40000)⟩, ⟨129, true, (107167/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨489, false, (162605945791/250000000000)⟩, ⟨148, false, (140674487293/200000000000)⟩, ⟨458, false, (99665423141/250000000000)⟩, ⟨345, false, (25532069711/50000000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 37, 38, 40, 45, 46, 50, 51, 52, 53, 56, 59, 67, 68, 69, 70, 71, 72, 73, 74, 77, 78, 80, 83, 85, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 84, [20, 28, 76], ⟨679, false, (189421/500000)⟩⟩, ⟨.polynomial 172, [36, 77, 52], ⟨289, true, (494877/1000000)⟩⟩, ⟨.polynomial 85, [21, 56, 75], ⟨345, true, (382331/1000000)⟩⟩, ⟨.polynomial 86, [22, 30, 74], ⟨134, true, (671987/1000000)⟩⟩, ⟨.polynomial 88, [77, 46, 43], ⟨456, true, (44013/125000)⟩⟩, ⟨.polynomial 173, [78, 21, 74], ⟨458, true, (15119/50000)⟩⟩, ⟨.polynomial 122, [77, 48, 31], ⟨146, true, (544223/1000000)⟩⟩, ⟨.polynomial 150, [78, 23, 56], ⟨148, true, (464893/1000000)⟩⟩]
def state67 : List Endpoint := [⟨148, true, (464893/1000000)⟩, ⟨146, true, (544223/1000000)⟩, ⟨458, true, (15119/50000)⟩, ⟨456, true, (44013/125000)⟩, ⟨134, true, (671987/1000000)⟩, ⟨345, true, (382331/1000000)⟩, ⟨289, true, (494877/1000000)⟩, ⟨679, false, (189421/500000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 89, [50, 46, 32], ⟨469, true, (555927/1000000)⟩⟩, ⟨.polynomial 3, [18, 64, 87, 16, 74], ⟨234, true, (148089/1000000)⟩⟩, ⟨.polynomial 174, [18, 68, 17, 13, 76], ⟨125, true, (135777/250000)⟩⟩, ⟨.polynomial 9, [23, 82, 93, 18, 17], ⟨14, true, (538291/1000000)⟩⟩, ⟨.polynomial 92, [2, 6, 20, 87, 75], ⟨248, true, (85943/500000)⟩⟩, ⟨.polynomial 175, [8, 70, 85, 6, 18], ⟨145, true, (73497/500000)⟩⟩, ⟨.polynomial 21, [99, 71, 95, 21, 61], ⟨129, true, (119089/1000000)⟩⟩, ⟨.polynomial 124, [25, 47, 96, 42, 38], ⟨139, true, (69259/500000)⟩⟩]
def state68 : List Endpoint := [⟨139, true, (69259/500000)⟩, ⟨129, true, (119089/1000000)⟩, ⟨145, true, (73497/500000)⟩, ⟨248, true, (85943/500000)⟩, ⟨14, true, (538291/1000000)⟩, ⟨125, true, (135777/250000)⟩, ⟨234, true, (148089/1000000)⟩, ⟨469, true, (555927/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 176, [12, 86, 0, 2, 59], ⟨149, true, (329/2500)⟩⟩, ⟨.polynomial 177, [45, 8, 93, 59, 16], ⟨246, true, (99313/500000)⟩⟩, ⟨.polynomial 178, [46, 59, 94, 43, 17], ⟨126, true, (116227/1000000)⟩⟩, ⟨.polynomial 179, [55, 60, 10, 72, 53], ⟨689, true, (71701/250000)⟩⟩, ⟨.polynomial 180, [51, 91, 102, 49, 26], ⟨17, true, (98537/250000)⟩⟩, ⟨.polynomial 181, [52, 53, 0, 22, 42], ⟨79, true, (210229/500000)⟩⟩, ⟨.polynomial 182, [35, 72, 23, 62, 39], ⟨278, true, (5789/25000)⟩⟩, ⟨.polynomial 127, [52, 65, 51, 94, 25], ⟨247, true, (181183/1000000)⟩⟩]
def state69 : List Endpoint := [⟨247, true, (181183/1000000)⟩, ⟨278, true, (5789/25000)⟩, ⟨79, true, (210229/500000)⟩, ⟨17, true, (98537/250000)⟩, ⟨689, true, (71701/250000)⟩, ⟨126, true, (116227/1000000)⟩, ⟨246, true, (99313/500000)⟩, ⟨149, true, (329/2500)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 157, [0, 56, 25, 95, 45], ⟨479, true, (2901/25000)⟩⟩, ⟨.polynomial 158, [53, 0, 26, 67, 24], ⟨247, true, (96307/500000)⟩⟩, ⟨.polynomial 158, [32, 25, 54, 1, 27], ⟨467, false, (60947/500000)⟩⟩, ⟨.polynomial 183, [56, 96, 4, 79, 42], ⟨257, true, (52007/250000)⟩⟩, ⟨.polynomial 184, [0, 60, 57, 65, 48], ⟨157, true, (166851/1000000)⟩⟩, ⟨.polynomial 159, [6, 66, 30, 98, 43], ⟨257, true, (113539/500000)⟩⟩, ⟨.polynomial 159, [7, 67, 31, 99, 52], ⟨789, true, (16427/62500)⟩⟩, ⟨.polynomial 160, [58, 73, 57, 102, 33], ⟨347, true, (162027/1000000)⟩⟩]
def state70 : List Endpoint := [⟨347, true, (162027/1000000)⟩, ⟨789, true, (16427/62500)⟩, ⟨257, true, (113539/500000)⟩, ⟨157, true, (166851/1000000)⟩, ⟨257, true, (52007/250000)⟩, ⟨467, false, (60947/500000)⟩, ⟨247, true, (96307/500000)⟩, ⟨479, true, (2901/25000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 161, [59, 101, 72, 3, 47], ⟨357, true, (153737/1000000)⟩⟩, ⟨.polynomial 161, [60, 102, 73, 4, 51], ⟨178, true, (302593/1000000)⟩⟩, ⟨.polynomial 185, [60, 3, 74, 58, 51], ⟨678, true, (8109/40000)⟩⟩, ⟨.polynomial 186, [77, 4, 10, 0, 34], ⟨478, true, (135749/1000000)⟩⟩, ⟨.polynomial 187, [39, 5, 34, 73, 56], ⟨589, true, (172489/500000)⟩⟩, ⟨.polynomial 188, [101, 36, 113, 6, 38], ⟨689, false, (550131/1000000)⟩⟩, ⟨.polynomial 189, [79, 7, 70, 18, 37], ⟨189, true, (37309/250000)⟩⟩, ⟨.polynomial 190, [20, 121, 67, 27, 68, 95, 41], ⟨24, true, (213857/500000)⟩⟩]
def state71 : List Endpoint := [⟨24, true, (213857/500000)⟩, ⟨189, true, (37309/250000)⟩, ⟨689, false, (550131/1000000)⟩, ⟨589, true, (172489/500000)⟩, ⟨478, true, (135749/1000000)⟩, ⟨678, true, (8109/40000)⟩, ⟨178, true, (302593/1000000)⟩, ⟨357, true, (153737/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨24, true, (213857/500000)⟩, ⟨189, true, (37309/250000)⟩, ⟨689, false, (550131/1000000)⟩, ⟨589, true, (172489/500000)⟩, ⟨478, true, (135749/1000000)⟩, ⟨678, true, (8109/40000)⟩, ⟨178, true, (302593/1000000)⟩, ⟨357, true, (153737/1000000)⟩, ⟨347, true, (162027/1000000)⟩, ⟨789, true, (16427/62500)⟩, ⟨257, true, (113539/500000)⟩, ⟨467, false, (60947/500000)⟩, ⟨247, true, (96307/500000)⟩, ⟨479, true, (2901/25000)⟩, ⟨278, true, (5789/25000)⟩, ⟨79, true, (210229/500000)⟩, ⟨17, true, (98537/250000)⟩, ⟨126, true, (116227/1000000)⟩, ⟨246, true, (99313/500000)⟩, ⟨149, true, (329/2500)⟩, ⟨139, true, (69259/500000)⟩, ⟨129, true, (119089/1000000)⟩, ⟨248, true, (85943/500000)⟩, ⟨14, true, (538291/1000000)⟩, ⟨125, true, (135777/250000)⟩, ⟨234, true, (148089/1000000)⟩, ⟨469, true, (555927/1000000)⟩, ⟨148, true, (464893/1000000)⟩, ⟨146, true, (544223/1000000)⟩, ⟨458, true, (15119/50000)⟩, ⟨134, true, (671987/1000000)⟩, ⟨345, true, (382331/1000000)⟩, ⟨679, false, (189421/500000)⟩, ⟨267, false, (37059/250000)⟩, ⟨279, true, (279399/500000)⟩, ⟨167, false, (97879/250000)⟩, ⟨259, true, (129533/250000)⟩, ⟨249, true, (824103/1000000)⟩, ⟨469, false, (24583/40000)⟩, ⟨124, true, (822581/1000000)⟩, ⟨245, true, (46229/100000)⟩, ⟨34, true, (7536/15625)⟩, ⟨237, true, (77811/500000)⟩, ⟨379, false, (504477/1000000)⟩, ⟨357, false, (43187/200000)⟩, ⟨279, false, (294719/500000)⟩, ⟨127, false, (19073/31250)⟩, ⟨679, true, (174101/500000)⟩, ⟨167, true, (172529/500000)⟩, ⟨137, true, (53977/125000)⟩, ⟨267, true, (29399/250000)⟩, ⟨127, true, (113031/200000)⟩, ⟨67, true, (3337/25000)⟩, ⟨27, true, (174749/500000)⟩, ⟨179, true, (104069/1000000)⟩, ⟨168, false, (499993/1000000)⟩, ⟨579, true, (67857/500000)⟩, ⟨378, true, (150923/1000000)⟩, ⟨169, true, (101547/1000000)⟩, ⟨467, true, (21233/200000)⟩, ⟨135, false, (125921/200000)⟩, ⟨138, false, (631003/1000000)⟩, ⟨245, false, (643739/1000000)⟩, ⟨239, true, (38239/125000)⟩, ⟨24, false, (19831/31250)⟩, ⟨12, false, (249/1000)⟩, ⟨489, false, (162605945791/250000000000)⟩, ⟨148, false, (140674487293/200000000000)⟩, ⟨458, false, (99665423141/250000000000)⟩, ⟨345, false, (25532069711/50000000000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 17, 18, 19, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 39, 40, 41, 42, 43, 44, 45, 47, 48, 51, 53, 57, 58, 60, 61, 64, 65, 67, 68, 69, 70, 71, 72, 73, 77, 80, 81, 82, 83, 84, 85, 86, 88, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 191, [54, 0, 34, 23, 21, 87, 46], ⟨49, true, (72989/125000)⟩⟩, ⟨.polynomial 192, [33, 65, 51, 0, 82, 88, 35], ⟨46, false, (291869/1000000)⟩⟩, ⟨.polynomial 193, [20, 88, 28, 92, 83, 25, 73], ⟨16, true, (68629/500000)⟩⟩, ⟨.polynomial 94, [42, 88, 30, 92, 25, 0, 1], ⟨128, true, (122767/250000)⟩⟩, ⟨.polynomial 94, [43, 89, 31, 93, 26, 1, 74], ⟨46, true, (171081/1000000)⟩⟩, ⟨.polynomial 95, [24, 94, 26, 0, 42, 2, 77], ⟨69, true, (83371/500000)⟩⟩, ⟨.polynomial 194, [16, 0, 62, 95, 42, 58, 51], ⟨56, true, (202981/1000000)⟩⟩, ⟨.polynomial 195, [58, 92, 13, 96, 21, 4, 77], ⟨67, true, (26853/200000)⟩⟩]
def state72 : List Endpoint := [⟨67, true, (26853/200000)⟩, ⟨56, true, (202981/1000000)⟩, ⟨69, true, (83371/500000)⟩, ⟨46, true, (171081/1000000)⟩, ⟨128, true, (122767/250000)⟩, ⟨16, true, (68629/500000)⟩, ⟨46, false, (291869/1000000)⟩, ⟨49, true, (72989/125000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 196, [62, 97, 42, 5, 29, 0, 54], ⟨69, true, (167723/1000000)⟩⟩, ⟨.polynomial 27, [40, 94, 38, 97, 89, 2, 7], ⟨358, true, (5657/20000)⟩⟩, ⟨.polynomial 131, [40, 95, 37, 98, 90, 7, 8], ⟨138, true, (202993/500000)⟩⟩, ⟨.polynomial 131, [41, 96, 38, 99, 91, 8, 72], ⟨46, true, (46947/250000)⟩⟩, ⟨.polynomial 197, [61, 97, 18, 100, 69, 9, 73], ⟨67, true, (141069/1000000)⟩⟩, ⟨.polynomial 198, [14, 53, 16, 52, 88, 35, 84], ⟨158, true, (210479/500000)⟩⟩, ⟨.polynomial 199, [1, 50, 29, 96, 5, 24, 46], ⟨25, true, (79337/200000)⟩⟩, ⟨.polynomial 200, [43, 25, 74, 39, 91, 97, 50], ⟨245, true, (485009/1000000)⟩⟩]
def state73 : List Endpoint := [⟨245, true, (485009/1000000)⟩, ⟨25, true, (79337/200000)⟩, ⟨158, true, (210479/500000)⟩, ⟨67, true, (141069/1000000)⟩, ⟨46, true, (46947/250000)⟩, ⟨138, true, (202993/500000)⟩, ⟨358, true, (5657/20000)⟩, ⟨69, true, (167723/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 201, [44, 52, 74, 0, 35, 98, 54], ⟨125, true, (69859/125000)⟩⟩, ⟨.polynomial 202, [76, 53, 30, 99, 43, 27, 49], ⟨245, true, (506907/1000000)⟩⟩, ⟨.polynomial 203, [96, 14, 92, 57, 22, 1, 64], ⟨458, true, (324469/1000000)⟩⟩, ⟨.polynomial 204, [5, 103, 8, 101, 9, 36, 79], ⟨268, true, (43591/250000)⟩⟩, ⟨.polynomial 205, [98, 0, 94, 38, 24, 102, 88], ⟨267, true, (59339/500000)⟩⟩, ⟨.polynomial 206, [95, 102, 30, 103, 77, 1, 54], ⟨589, true, (95719/250000)⟩⟩, ⟨.polynomial 207, [3, 64, 12, 34, 102, 32, 91], ⟨278, true, (246931/1000000)⟩⟩, ⟨.polynomial 208, [102, 57, 81, 65, 43, 2, 69], ⟨369, true, (137973/1000000)⟩⟩]
def state74 : List Endpoint := [⟨369, true, (137973/1000000)⟩, ⟨278, true, (246931/1000000)⟩, ⟨589, true, (95719/250000)⟩, ⟨267, true, (59339/500000)⟩, ⟨268, true, (43591/250000)⟩, ⟨458, true, (324469/1000000)⟩, ⟨245, true, (506907/1000000)⟩, ⟨125, true, (69859/125000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨369, true, (137973/1000000)⟩, ⟨278, true, (246931/1000000)⟩, ⟨589, true, (95719/250000)⟩, ⟨267, true, (59339/500000)⟩, ⟨268, true, (43591/250000)⟩, ⟨245, true, (506907/1000000)⟩, ⟨25, true, (79337/200000)⟩, ⟨46, true, (46947/250000)⟩, ⟨138, true, (202993/500000)⟩, ⟨358, true, (5657/20000)⟩, ⟨189, true, (37309/250000)⟩, ⟨689, false, (550131/1000000)⟩, ⟨478, true, (135749/1000000)⟩, ⟨678, true, (8109/40000)⟩, ⟨357, true, (153737/1000000)⟩, ⟨347, true, (162027/1000000)⟩, ⟨257, true, (113539/500000)⟩, ⟨467, false, (60947/500000)⟩, ⟨247, true, (96307/500000)⟩, ⟨479, true, (2901/25000)⟩, ⟨79, true, (210229/500000)⟩, ⟨17, true, (98537/250000)⟩, ⟨126, true, (116227/1000000)⟩, ⟨246, true, (99313/500000)⟩, ⟨149, true, (329/2500)⟩, ⟨129, true, (119089/1000000)⟩, ⟨14, true, (538291/1000000)⟩, ⟨234, true, (148089/1000000)⟩, ⟨469, true, (555927/1000000)⟩, ⟨148, true, (464893/1000000)⟩, ⟨146, true, (544223/1000000)⟩, ⟨134, true, (671987/1000000)⟩, ⟨679, false, (189421/500000)⟩, ⟨279, true, (279399/500000)⟩, ⟨259, true, (129533/250000)⟩, ⟨249, true, (824103/1000000)⟩, ⟨469, false, (24583/40000)⟩, ⟨124, true, (822581/1000000)⟩, ⟨34, true, (7536/15625)⟩, ⟨237, true, (77811/500000)⟩, ⟨379, false, (504477/1000000)⟩, ⟨357, false, (43187/200000)⟩, ⟨279, false, (294719/500000)⟩, ⟨127, false, (19073/31250)⟩, ⟨679, true, (174101/500000)⟩, ⟨167, true, (172529/500000)⟩, ⟨127, true, (113031/200000)⟩, ⟨27, true, (174749/500000)⟩, ⟨179, true, (104069/1000000)⟩, ⟨168, false, (499993/1000000)⟩, ⟨579, true, (67857/500000)⟩, ⟨378, true, (150923/1000000)⟩, ⟨135, false, (125921/200000)⟩, ⟨245, false, (643739/1000000)⟩, ⟨239, true, (38239/125000)⟩, ⟨24, false, (19831/31250)⟩, ⟨12, false, (249/1000)⟩, ⟨489, false, (162605945791/250000000000)⟩, ⟨148, false, (140674487293/200000000000)⟩, ⟨345, false, (25532069711/50000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 6, 9, 12, 13, 14, 25, 26, 28, 29, 31, 32, 34, 35, 36, 37, 39, 40, 41, 42, 43, 45, 47, 49, 50, 51, 52, 54, 56, 58, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 75, 77, 78, 79, 80, 81, 84, 86, 87, 88, 89, 90, 91, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 111, 112, 113, 114] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 165, [64, 18, 24, 16, 66, 46, 42], ⟨145, true, (170257/1000000)⟩⟩, ⟨.polynomial 209, [11, 17, 3, 47, 65, 2, 43], ⟨158, true, (92711/200000)⟩⟩, ⟨.polynomial 210, [0, 56, 10, 36, 11, 27, 54], ⟨289, true, (612837/1000000)⟩⟩, ⟨.polynomial 211, [2, 36, 68, 37, 70, 28, 63], ⟨157, true, (88131/500000)⟩⟩, ⟨.polynomial 212, [26, 19, 49, 31, 7, 35, 47], ⟨346, true, (61311/250000)⟩⟩, ⟨.polynomial 213, [7, 44, 2, 19, 39, 56, 45], ⟨258, true, (459877/1000000)⟩⟩, ⟨.polynomial 214, [36, 78, 28, 75, 29, 14, 67], ⟨368, true, (162547/1000000)⟩⟩, ⟨.polynomial 215, [72, 79, 53, 76, 25, 15, 68], ⟨378, true, (15951/100000)⟩⟩]
def state75 : List Endpoint := [⟨378, true, (15951/100000)⟩, ⟨368, true, (162547/1000000)⟩, ⟨258, true, (459877/1000000)⟩, ⟨346, true, (61311/250000)⟩, ⟨157, true, (88131/500000)⟩, ⟨289, true, (612837/1000000)⟩, ⟨158, true, (92711/200000)⟩, ⟨145, true, (170257/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 166, [14, 73, 24, 34, 55, 7, 69], ⟨57, true, (250157/1000000)⟩⟩, ⟨.polynomial 216, [80, 38, 13, 8, 3, 39, 70], ⟨568, true, (92451/250000)⟩⟩, ⟨.polynomial 217, [85, 22, 3, 84, 83, 25, 27], ⟨38, true, (351207/1000000)⟩⟩, ⟨.polynomial 104, [74, 46, 12, 77, 5, 30, 68], ⟨257, true, (47037/200000)⟩⟩, ⟨.polynomial 218, [25, 78, 75, 40, 2, 31, 69], ⟨567, true, (3489/20000)⟩⟩, ⟨.polynomial 105, [51, 76, 82, 4, 2, 80, 54], ⟨48, true, (466719/1000000)⟩⟩, ⟨.polynomial 106, [41, 77, 83, 2, 86, 81, 55], ⟨248, true, (51281/250000)⟩⟩, ⟨.polynomial 41, [0, 65, 12, 82, 50, 78, 72], ⟨257, true, (248259/1000000)⟩⟩]
def state76 : List Endpoint := [⟨257, true, (248259/1000000)⟩, ⟨248, true, (51281/250000)⟩, ⟨48, true, (466719/1000000)⟩, ⟨567, true, (3489/20000)⟩, ⟨257, true, (47037/200000)⟩, ⟨38, true, (351207/1000000)⟩, ⟨568, true, (92451/250000)⟩, ⟨57, true, (250157/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨257, true, (248259/1000000)⟩, ⟨248, true, (51281/250000)⟩, ⟨48, true, (466719/1000000)⟩, ⟨567, true, (3489/20000)⟩, ⟨378, true, (15951/100000)⟩, ⟨368, true, (162547/1000000)⟩, ⟨346, true, (61311/250000)⟩, ⟨157, true, (88131/500000)⟩, ⟨369, true, (137973/1000000)⟩, ⟨268, true, (43591/250000)⟩, ⟨245, true, (506907/1000000)⟩, ⟨46, true, (46947/250000)⟩, ⟨138, true, (202993/500000)⟩, ⟨689, false, (550131/1000000)⟩, ⟨478, true, (135749/1000000)⟩, ⟨347, true, (162027/1000000)⟩, ⟨247, true, (96307/500000)⟩, ⟨479, true, (2901/25000)⟩, ⟨79, true, (210229/500000)⟩, ⟨17, true, (98537/250000)⟩, ⟨126, true, (116227/1000000)⟩, ⟨246, true, (99313/500000)⟩, ⟨14, true, (538291/1000000)⟩, ⟨469, true, (555927/1000000)⟩, ⟨146, true, (544223/1000000)⟩, ⟨134, true, (671987/1000000)⟩, ⟨679, false, (189421/500000)⟩, ⟨279, true, (279399/500000)⟩, ⟨259, true, (129533/250000)⟩, ⟨249, true, (824103/1000000)⟩, ⟨469, false, (24583/40000)⟩, ⟨124, true, (822581/1000000)⟩, ⟨357, false, (43187/200000)⟩, ⟨679, true, (174101/500000)⟩, ⟨179, true, (104069/1000000)⟩, ⟨168, false, (499993/1000000)⟩, ⟨245, false, (643739/1000000)⟩, ⟨24, false, (19831/31250)⟩, ⟨12, false, (249/1000)⟩, ⟨148, false, (140674487293/200000000000)⟩, ⟨345, false, (25532069711/50000000000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 8, 9, 11, 12, 16, 20, 21, 23, 24, 27, 28, 31, 34, 35, 36, 37, 38, 39, 42, 44, 46, 47, 48, 49, 50, 51, 52, 53, 57, 60, 64, 65, 69, 71, 72, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 92, 93] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 109, [25, 43, 12, 47, 49, 7, 39], ⟨357, true, (33167/200000)⟩⟩, ⟨.polynomial 219, [7, 44, 6, 48, 50, 4, 33], ⟨468, true, (125381/500000)⟩⟩, ⟨.polynomial 136, [26, 30, 22, 48, 23, 46, 43], ⟨569, true, (178073/500000)⟩⟩, ⟨.polynomial 137, [52, 23, 4, 51, 54, 27, 38], ⟨234, true, (160999/1000000)⟩⟩, ⟨.polynomial 45, [35, 56, 26, 13, 59, 2, 41], ⟨168, true, (305203/1000000)⟩⟩, ⟨.polynomial 220, [1, 38, 20, 55, 21, 13, 35], ⟨237, true, (79489/500000)⟩⟩, ⟨.polynomial 221, [55, 56, 7, 14, 57, 29, 19], ⟨234, true, (80573/500000)⟩⟩, ⟨.polynomial 222, [6, 57, 7, 15, 1, 4, 33], ⟨235, true, (140289/500000)⟩⟩]
def state77 : List Endpoint := [⟨235, true, (140289/500000)⟩, ⟨234, true, (80573/500000)⟩, ⟨237, true, (79489/500000)⟩, ⟨168, true, (305203/1000000)⟩, ⟨234, true, (160999/1000000)⟩, ⟨569, true, (178073/500000)⟩, ⟨468, true, (125381/500000)⟩, ⟨357, true, (33167/200000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 223, [1, 51, 18, 12, 0, 22, 48], ⟨278, true, (6557/25000)⟩⟩, ⟨.polynomial 48, [55, 0, 37, 23, 38, 52, 45], ⟨789, true, (266209/1000000)⟩⟩, ⟨.polynomial 224, [64, 0, 19, 28, 62, 37, 36], ⟨28, true, (99011/250000)⟩⟩, ⟨.polynomial 225, [35, 1, 6, 28, 9, 45, 37], ⟨148, true, (54479/100000)⟩⟩, ⟨.polynomial 139, [50, 34, 53], ⟨24, false, (292339/500000)⟩⟩, ⟨.polynomial 226, [0, 2, 15], ⟨248, true, (55617/200000)⟩⟩, ⟨.polynomial 54, [67, 33, 59], ⟨14, true, (145037/250000)⟩⟩, ⟨.polynomial 167, [36, 35, 39], ⟨124, true, (214769/250000)⟩⟩]
def state78 : List Endpoint := [⟨124, true, (214769/250000)⟩, ⟨14, true, (145037/250000)⟩, ⟨248, true, (55617/200000)⟩, ⟨24, false, (292339/500000)⟩, ⟨148, true, (54479/100000)⟩, ⟨28, true, (99011/250000)⟩, ⟨789, true, (266209/1000000)⟩, ⟨278, true, (6557/25000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨124, true, (214769/250000)⟩, ⟨14, true, (145037/250000)⟩, ⟨248, true, (55617/200000)⟩, ⟨24, false, (292339/500000)⟩, ⟨148, true, (54479/100000)⟩, ⟨28, true, (99011/250000)⟩, ⟨46, true, (46947/250000)⟩, ⟨126, true, (116227/1000000)⟩, ⟨246, true, (99313/500000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 27, 36, 37, 57, 58, 68, 70] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 167, [9, 8, 7], ⟨146, false, (139779/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,8, false⟩, [4, 9, 7, 13, 6, 3], ⟨268, true, (22347/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [12, 0, 13, 14, 3, 2, 6], ⟨146, true, (61031/100000)⟩⟩]
def state79 : List Endpoint := [⟨146, true, (61031/100000)⟩, ⟨268, true, (22347/125000)⟩, ⟨146, false, (139779/250000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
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
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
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
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  exact false_of_endpoints (index := areaIndex (4,1,6))
    (l := 0) (u := 2) (low := (61031/100000)) (high := (139779/250000))
    hstate79 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRpppmp.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rpppmpmm
