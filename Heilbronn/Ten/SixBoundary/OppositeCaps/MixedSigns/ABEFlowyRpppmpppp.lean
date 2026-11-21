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

/-! The scalar contradiction of the AB/EF route Rpppmpppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rpppmpppp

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

def facts : List SFact := [Bracket.fact (0,8,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,2) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (7,2,9) false, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) true] ++ base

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
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) true hHQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb16 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht8 (by rfl)
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,8) false) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht16 (by rfl)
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
  have hf21 : SFact.Holds W (Bracket.fact (0,8,7) true) := by
    apply Bracket.fact_intro (0,8,7) true
    exact p.entry_cap_outside (k := 0) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb22 := (Bracket.fact (0,8,7) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨459, false, (28945882733/62500000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5463177659/11000000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨125, false, (413764206491/500000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (81298053931/125000000000)⟩, ⟨235, false, (92923/125000)⟩, ⟨18, false, (374897/500000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨49, false, (209435824087/250000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨13, false, (81297539141/125000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨12, false, (102835371791/250000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (324000163653/1375000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (25743655491/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109840076979/250000000000)⟩, ⟨345, true, (33147/250000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (142075128171/500000000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRpppmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,9) true (28945882733/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((28945882733/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (2,3,5) true (92923/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((92923/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (374897/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((374897/500000))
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
    cap_seed hs (0,4,9) true (209435824087/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((209435824087/250000000000))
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
    cap_seed hs (0,2,1) true (102835371791/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((102835371791/250000000000))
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
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (324000163653/1375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-324000163653/1375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (25743655491/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-25743655491/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (142075128171/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-142075128171/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(-1,[245, 269]), (1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,5,6,8,9⟩
def clause : Clause := [[(-1,[256, 289]), (-1,[258, 269]), (1,[259, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨6,2,5,8,9⟩
def clause : Clause := [[(-1,[256, 689]), (1,[268, 569]), (-1,[269, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,2,3,4,1⟩
def clause : Clause := [[(-1,[238, 148]), (1,[248, 138]), (-1,[128, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,2,4,5,8⟩
def clause : Clause := [[(1,[249, 589]), (-1,[259, 489]), (-1,[289, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 4 2 1 7 8
def clause : Clause := [[(-1,[127, 48]), (-1,[178, 24]), (1,[278, 14]), (-1,[128, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 1 2 7 8 9
def clause : Clause := [[(-1,[278, 19]), (-1,[789, 12]), (1,[289, 17]), (-1,[279, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 7 2 4 1 8
def clause : Clause := [[(1,[124, 78]), (-1,[148, 27]), (-1,[128, 47]), (-1,[248, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 8 2 1 6 7
def clause : Clause := [[(-1,[126, 78]), (1,[167, 28]), (-1,[267, 18]), (-1,[127, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 8 2 6 7 9
def clause : Clause := [[(-1,[267, 89]), (1,[679, 28]), (-1,[279, 68]), (-1,[269, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(-1,[36, 258]), (1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 6 0 1 7 8
def clause : Clause := [[(1,[17, 268]), (-1,[178, 26]), (-1,[78, 126]), (-1,[18, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 8 3 1 7 9
def clause : Clause := [[(1,[137, 289]), (-1,[179, 238]), (-1,[379, 128]), (-1,[139, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 9 4 1 7 8
def clause : Clause := [[(1,[147, 289]), (-1,[178, 249]), (-1,[478, 129]), (-1,[148, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 8 0 4 1 7
def clause : Clause := [[(1,[14, 378]), (-1,[147, 38]), (-1,[17, 348]), (-1,[47, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 1 8 0 2 4 7
def clause : Clause := [[(-1,[24, 178]), (1,[247, 18]), (-1,[47, 128]), (-1,[27, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 8 0 2 5 7
def clause : Clause := [[(-1,[25, 178]), (-1,[257, 18]), (1,[57, 128]), (-1,[27, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 8 2 4 7 9
def clause : Clause := [[(-1,[247, 189]), (1,[479, 128]), (-1,[279, 148]), (-1,[249, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 7 2 4 1 8
def clause : Clause := [[(1,[124, 678]), (-1,[148, 267]), (-1,[128, 467]), (-1,[248, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (-1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (1,6,7,8)
def clause : Clause := [[(-1,[167]), (-1,[178]), (1,[168]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.supportPent (0,7,4,8,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,8)]), (1,[(2,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,8)]), (1,[(2,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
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
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,1,8) 7
def clause : Clause := [[(1,[18]), (-1,[17]), (-1,[178]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨2,1,6,7,8⟩
def clause : Clause := [[(-1,[126, 278]), (1,[127, 268]), (-1,[128, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨2,1,6,8,9⟩
def clause : Clause := [[(1,[126, 289]), (-1,[128, 269]), (-1,[129, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨8,0,2,1,9⟩
def clause : Clause := [[(-1,[28, 189]), (-1,[18, 289]), (1,[89, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 0 8 2 3 6 7
def clause : Clause := [[(-1,[236, 78]), (1,[367, 28]), (-1,[267, 38]), (-1,[237, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(-1,[256, 89]), (1,[569, 28]), (-1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 2 9 0 4 7 8
def clause : Clause := [[(-1,[47, 289]), (-1,[478, 29]), (1,[78, 249]), (-1,[48, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 7 8 2 4 5 1
def clause : Clause := [[(-1,[245, 178]), (-1,[145, 278]), (-1,[125, 478]), (1,[124, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 7 9 0 2 1 8
def clause : Clause := [[(-1,[12, 789]), (1,[128, 79]), (-1,[18, 279]), (-1,[28, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.supportPent (3,8,4,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (1,6,8) 7
def clause : Clause := [[(1,[168]), (-1,[167]), (-1,[678]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (1,[246, 127]), (-1,[247, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨8,2,1,7,9⟩
def clause : Clause := [[(1,[128, 789]), (-1,[278, 189]), (-1,[289, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 2 9 5 1 6 8
def clause : Clause := [[(1,[156, 289]), (-1,[168, 259]), (-1,[568, 129]), (-1,[158, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 1 8 2 4 6 7
def clause : Clause := [[(-1,[246, 178]), (-1,[467, 128]), (-1,[267, 148]), (1,[247, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 7 8 2 4 5 9
def clause : Clause := [[(-1,[245, 789]), (-1,[459, 278]), (-1,[259, 478]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (2,1,7,8)
def clause : Clause := [[(-1,[127]), (-1,[278]), (1,[128]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 1 6 2 5 8 9
def clause : Clause := [[(-1,[258, 169]), (-1,[589, 126]), (1,[289, 156]), (-1,[259, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (-1,[127, 478]), (1,[278, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.supportPent (8,6,0,7,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C101

namespace C102
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(1,[246, 279]), (-1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨8,3,4,5,6⟩
def clause : Clause := [[(-1,[348, 568]), (1,[358, 468]), (-1,[368, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 2 7 3 1 6 9
def clause : Clause := [[(-1,[136, 279]), (-1,[169, 237]), (1,[369, 127]), (-1,[139, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(1,[46, 289]), (-1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 1 6 2 4 5 9
def clause : Clause := [[(-1,[245, 169]), (-1,[459, 126]), (-1,[259, 146]), (1,[249, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨0,3,1,6,8⟩
def clause : Clause := [[(-1,[13, 68]), (-1,[36, 18]), (1,[38, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(1,[246, 167]), (-1,[126, 467]), (-1,[267, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨9,2,5,1,8⟩
def clause : Clause := [[(1,[259, 189]), (-1,[129, 589]), (-1,[289, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨2,6,7,8,9⟩
def clause : Clause := [[(-1,[267, 289]), (1,[268, 279]), (-1,[269, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(-1,[246, 169]), (1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨7,0,2,4,8⟩
def clause : Clause := [[(-1,[27, 478]), (-1,[47, 278]), (1,[78, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 4 6 3 1 7 9
def clause : Clause := [[(1,[137, 469]), (-1,[179, 346]), (-1,[379, 146]), (-1,[139, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 7 8 4 5 1 6
def clause : Clause := [[(-1,[145, 678]), (-1,[156, 478]), (1,[146, 578]), (-1,[456, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨4,0,2,7,8⟩
def clause : Clause := [[(-1,[24, 478]), (-1,[47, 248]), (1,[48, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨6,2,4,7,9⟩
def clause : Clause := [[(1,[246, 679]), (-1,[267, 469]), (-1,[269, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(1,[247, 167]), (-1,[127, 467]), (-1,[267, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨7,2,1,8,9⟩
def clause : Clause := [[(1,[127, 789]), (-1,[278, 179]), (-1,[279, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(-1,[24]), (-1,[47]), (1,[27]), (1,[247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨7,2,4,6,9⟩
def clause : Clause := [[(1,[247, 679]), (-1,[267, 479]), (-1,[279, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨7,4,6,8,9⟩
def clause : Clause := [[(-1,[467, 789]), (-1,[478, 679]), (1,[479, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨8,0,2,4,7⟩
def clause : Clause := [[(-1,[28, 478]), (1,[48, 278]), (-1,[78, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(1,[46, 128]), (-1,[468, 12]), (-1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 4 6 2 7 8 9
def clause : Clause := [[(1,[278, 469]), (-1,[789, 246]), (-1,[289, 467]), (-1,[279, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,8,2) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C55.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C56.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 9) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C57.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 1) (W 2) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C58.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 2) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,7,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,6,0,7,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [23, 87, 73], ⟨268, false, (178287/500000)⟩⟩, ⟨.polynomial 1, [85, 74, 83, 79, 20], ⟨56, true, (79953/500000)⟩⟩, ⟨.polynomial 2, [72, 67, 70, 68, 7], ⟨234, true, (108011/1000000)⟩⟩, ⟨.polynomial 3, [70, 58, 67, 66, 9], ⟨246, true, (4869/40000)⟩⟩, ⟨.polynomial 4, [67, 57, 65, 59, 10], ⟨268, true, (4869/40000)⟩⟩, ⟨.polynomial 5, [89, 55, 85, 57, 27], ⟨358, true, (123969/1000000)⟩⟩, ⟨.polynomial 6, [72, 46, 71, 49, 16], ⟨148, true, (13861/125000)⟩⟩, ⟨.polynomial 7, [72, 46, 71, 47, 17], ⟨489, true, (106073/1000000)⟩⟩]
def state0 : List Endpoint := [⟨489, true, (106073/1000000)⟩, ⟨148, true, (13861/125000)⟩, ⟨358, true, (123969/1000000)⟩, ⟨268, true, (4869/40000)⟩, ⟨246, true, (4869/40000)⟩, ⟨234, true, (108011/1000000)⟩, ⟨56, true, (79953/500000)⟩, ⟨268, false, (178287/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [96, 46, 83, 74, 25], ⟨129, true, (48807/500000)⟩⟩, ⟨.polynomial 9, [92, 43, 84, 58, 24], ⟨139, true, (54909/500000)⟩⟩, ⟨.polynomial 10, [67, 44, 1, 45, 17], ⟨189, true, (105789/1000000)⟩⟩, ⟨.polynomial 11, [74, 39, 66, 43, 10], ⟨569, true, (29107/200000)⟩⟩, ⟨.polynomial 12, [92, 52, 90, 62, 15], ⟨48, true, (104487/1000000)⟩⟩, ⟨.polynomial 13, [81, 6, 70, 63, 15], ⟨248, true, (27121/250000)⟩⟩, ⟨.polynomial 14, [78, 48, 5, 53, 20], ⟨149, true, (99033/1000000)⟩⟩, ⟨.polynomial 15, [75, 7, 68, 54, 23], ⟨589, true, (21493/200000)⟩⟩]
def state1 : List Endpoint := [⟨589, true, (21493/200000)⟩, ⟨149, true, (99033/1000000)⟩, ⟨248, true, (27121/250000)⟩, ⟨48, true, (104487/1000000)⟩, ⟨569, true, (29107/200000)⟩, ⟨189, true, (105789/1000000)⟩, ⟨139, true, (54909/500000)⟩, ⟨129, true, (48807/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [87, 95, 64, 106, 78, 101, 34], ⟨237, true, (113507/1000000)⟩⟩, ⟨.polynomial 17, [75, 4, 47, 107, 74, 96, 34], ⟨278, true, (39891/250000)⟩⟩, ⟨.polynomial 18, [0, 93, 45, 106, 72, 94, 22], ⟨17, true, (28919/250000)⟩⟩, ⟨.polynomial 19, [85, 92, 12, 106, 5, 96, 24], ⟨46, true, (6337/62500)⟩⟩, ⟨.polynomial 20, [13, 106, 77, 99, 6, 1, 29], ⟨78, true, (123607/1000000)⟩⟩, ⟨.polynomial 21, [80, 0, 77, 97, 79, 94, 44], ⟨167, true, (116831/1000000)⟩⟩, ⟨.polynomial 22, [78, 94, 76, 95, 77, 1, 45], ⟨679, true, (116831/1000000)⟩⟩, ⟨.polynomial 23, [105, 84, 96, 94, 103, 86, 48], ⟨368, true, (112813/1000000)⟩⟩]
def state2 : List Endpoint := [⟨368, true, (112813/1000000)⟩, ⟨679, true, (116831/1000000)⟩, ⟨167, true, (116831/1000000)⟩, ⟨78, true, (123607/1000000)⟩, ⟨46, true, (6337/62500)⟩, ⟨17, true, (28919/250000)⟩, ⟨278, true, (39891/250000)⟩, ⟨237, true, (113507/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [54, 111, 3, 83, 100, 80, 23], ⟨17, true, (129261/1000000)⟩⟩, ⟨.polynomial 25, [54, 93, 69, 82, 15, 7, 29], ⟨137, true, (51779/500000)⟩⟩, ⟨.polynomial 26, [56, 90, 62, 17, 19, 80, 30], ⟨147, true, (59681/500000)⟩⟩, ⟨.polynomial 27, [0, 107, 2, 77, 106, 73, 44], ⟨378, true, (95053/1000000)⟩⟩, ⟨.polynomial 28, [112, 64, 22, 107, 108, 69, 42], ⟨347, true, (14913/125000)⟩⟩, ⟨.polynomial 29, [119, 59, 108, 86, 115, 22, 42], ⟨247, true, (80973/500000)⟩⟩, ⟨.polynomial 30, [119, 60, 92, 106, 116, 65, 35], ⟨57, true, (28083/200000)⟩⟩, ⟨.polynomial 31, [1, 20, 85, 24, 95, 61, 36], ⟨479, true, (67209/500000)⟩⟩]
def state3 : List Endpoint := [⟨479, true, (67209/500000)⟩, ⟨57, true, (28083/200000)⟩, ⟨247, true, (80973/500000)⟩, ⟨347, true, (14913/125000)⟩, ⟨378, true, (95053/1000000)⟩, ⟨147, true, (59681/500000)⟩, ⟨137, true, (51779/500000)⟩, ⟨17, true, (129261/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [25, 88, 89, 69, 18, 10, 41], ⟨678, true, (100151/1000000)⟩⟩, ⟨.polynomial 33, [18, 15, 24, 69, 97, 63, 42], ⟨789, true, (102317/1000000)⟩⟩, ⟨.polynomial 34, [121, 107, 29], ⟨28, true, (12309/40000)⟩⟩, ⟨.polynomial 35, [117, 108, 11], ⟨38, true, (298813/1000000)⟩⟩, ⟨.polynomial 36, [115, 11, 9], ⟨14, true, (341623/1000000)⟩⟩, ⟨.polynomial 37, [6, 16, 68], ⟨58, true, (178511/500000)⟩⟩, ⟨.polynomial 38, [13, 17, 68], ⟨18, true, (86467/250000)⟩⟩, ⟨.polynomial 39, [22, 101, 87], ⟨235, true, (299507/1000000)⟩⟩]
def state4 : List Endpoint := [⟨235, true, (299507/1000000)⟩, ⟨18, true, (86467/250000)⟩, ⟨58, true, (178511/500000)⟩, ⟨14, true, (341623/1000000)⟩, ⟨38, true, (298813/1000000)⟩, ⟨28, true, (12309/40000)⟩, ⟨789, true, (102317/1000000)⟩, ⟨678, true, (100151/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [10, 102, 81], ⟨245, true, (173973/500000)⟩⟩, ⟨.polynomial 41, [11, 49, 9], ⟨279, false, (72451/125000)⟩⟩, ⟨.polynomial 42, [105, 97, 30], ⟨259, true, (66307/200000)⟩⟩, ⟨.polynomial 43, [105, 25, 74], ⟨258, true, (86391/250000)⟩⟩, ⟨.polynomial 44, [103, 100, 22], ⟨127, true, (302831/1000000)⟩⟩, ⟨.polynomial 45, [101, 100, 22], ⟨279, true, (302831/1000000)⟩⟩, ⟨.polynomial 46, [20, 18, 76], ⟨138, true, (291611/1000000)⟩⟩, ⟨.polynomial 47, [19, 91, 13], ⟨389, true, (29037/100000)⟩⟩]
def state5 : List Endpoint := [⟨389, true, (29037/100000)⟩, ⟨138, true, (291611/1000000)⟩, ⟨279, true, (302831/1000000)⟩, ⟨127, true, (302831/1000000)⟩, ⟨258, true, (86391/250000)⟩, ⟨259, true, (66307/200000)⟩, ⟨279, false, (72451/125000)⟩, ⟨245, true, (173973/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨389, true, (29037/100000)⟩, ⟨138, true, (291611/1000000)⟩, ⟨279, true, (302831/1000000)⟩, ⟨127, true, (302831/1000000)⟩, ⟨258, true, (86391/250000)⟩, ⟨259, true, (66307/200000)⟩, ⟨279, false, (72451/125000)⟩, ⟨245, true, (173973/500000)⟩, ⟨235, true, (299507/1000000)⟩, ⟨18, true, (86467/250000)⟩, ⟨58, true, (178511/500000)⟩, ⟨14, true, (341623/1000000)⟩, ⟨38, true, (298813/1000000)⟩, ⟨28, true, (12309/40000)⟩, ⟨789, true, (102317/1000000)⟩, ⟨678, true, (100151/1000000)⟩, ⟨479, true, (67209/500000)⟩, ⟨57, true, (28083/200000)⟩, ⟨247, true, (80973/500000)⟩, ⟨347, true, (14913/125000)⟩, ⟨147, true, (59681/500000)⟩, ⟨17, true, (129261/1000000)⟩, ⟨679, true, (116831/1000000)⟩, ⟨167, true, (116831/1000000)⟩, ⟨46, true, (6337/62500)⟩, ⟨589, true, (21493/200000)⟩, ⟨149, true, (99033/1000000)⟩, ⟨248, true, (27121/250000)⟩, ⟨48, true, (104487/1000000)⟩, ⟨189, true, (105789/1000000)⟩, ⟨139, true, (54909/500000)⟩, ⟨129, true, (48807/500000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨358, true, (123969/1000000)⟩, ⟨268, true, (4869/40000)⟩, ⟨246, true, (4869/40000)⟩, ⟨234, true, (108011/1000000)⟩, ⟨56, true, (79953/500000)⟩, ⟨459, false, (28945882733/62500000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5463177659/11000000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨125, false, (413764206491/500000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (81298053931/125000000000)⟩, ⟨235, false, (92923/125000)⟩, ⟨18, false, (374897/500000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨49, false, (209435824087/250000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨13, false, (81297539141/125000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨12, false, (102835371791/250000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (324000163653/1375000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (25743655491/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109840076979/250000000000)⟩, ⟨345, true, (33147/250000)⟩, ⟨289, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 25, 26, 28, 32, 33, 34, 35, 37, 38, 39, 40, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 78, 81, 82, 83, 84, 85, 87, 88, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 107, 110, 111, 112, 116, 117, 118, 121, 122, 123, 127, 129, 130, 132, 134, 135, 136, 139] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [20, 70, 23], ⟨146, true, (329193/1000000)⟩⟩, ⟨.polynomial 49, [24, 66, 16], ⟨168, true, (154991/500000)⟩⟩, ⟨.polynomial 50, [17, 24, 16], ⟨689, true, (319299/1000000)⟩⟩, ⟨.polynomial 51, [104, 64], ⟨78, true, (5241/40000)⟩⟩, ⟨.polynomial 52, [105, 10], ⟨29, true, (4837/40000)⟩⟩, ⟨.polynomial 53, [16, 61], ⟨15, true, (55601/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [70, 41, 30, 108, 18, 97, 86], ⟨368, true, (32327/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,8, true⟩, [70, 96, 44, 109, 35, 34, 79], ⟨468, true, (12267/125000)⟩⟩]
def state6 : List Endpoint := [⟨468, true, (12267/125000)⟩, ⟨368, true, (32327/250000)⟩, ⟨15, true, (55601/500000)⟩, ⟨29, true, (4837/40000)⟩, ⟨78, true, (5241/40000)⟩, ⟨689, true, (319299/1000000)⟩, ⟨168, true, (154991/500000)⟩, ⟨146, true, (329193/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [69, 42, 102, 110, 105, 26, 77], ⟨467, true, (104817/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [68, 87, 26, 107, 105, 39, 76], ⟨179, true, (47861/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [67, 3, 104, 109, 110, 20], ⟨56, true, (172729/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [68, 4, 105, 110, 70, 44], ⟨356, false, (561931/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [69, 5, 106, 111, 6, 91, 80], ⟨156, true, (9687/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [70, 6, 107, 112, 109, 43, 42], ⟨169, true, (19573/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [69, 34, 35, 111, 27, 41, 100], ⟨278, true, (8513/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [70, 35, 36, 112, 27, 95, 16], ⟨378, true, (75199/500000)⟩⟩]
def state7 : List Endpoint := [⟨378, true, (75199/500000)⟩, ⟨278, true, (8513/40000)⟩, ⟨169, true, (19573/200000)⟩, ⟨156, true, (9687/50000)⟩, ⟨356, false, (561931/1000000)⟩, ⟨56, true, (172729/1000000)⟩, ⟨179, true, (47861/500000)⟩, ⟨467, true, (104817/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [71, 36, 37, 113, 110, 8, 14], ⟨678, true, (60399/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,3, false⟩, [68, 82, 13, 38, 121, 110, 108], ⟨237, true, (125503/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 2,1, false⟩, [69, 83, 14, 39, 121, 61], ⟨127, false, (575927/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [69, 97, 107, 1, 46, 99, 91], ⟨478, true, (94937/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [69, 97, 107, 112, 22, 95, 10], ⟨679, true, (123393/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [68, 20, 108, 56, 26, 92, 88], ⟨569, true, (182847/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,1, true⟩, [68, 38, 24, 40, 69, 48], ⟨147, false, (195973/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [69, 39, 25, 41, 69], ⟨479, false, (82239/200000)⟩⟩]
def state8 : List Endpoint := [⟨479, false, (82239/200000)⟩, ⟨147, false, (195973/500000)⟩, ⟨569, true, (182847/1000000)⟩, ⟨679, true, (123393/1000000)⟩, ⟨478, true, (94937/1000000)⟩, ⟨127, false, (575927/1000000)⟩, ⟨237, true, (125503/1000000)⟩, ⟨678, true, (60399/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 4,5, true⟩, [68, 2, 108, 113, 72, 62], ⟨456, false, (575297/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,8, false⟩, [6, 48, 110, 112, 111, 10], ⟨268, true, (146433/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [7, 49, 111, 113, 62, 107, 45], ⟨346, true, (8167/50000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [70, 25, 1, 114, 32, 94, 52], ⟨569, true, (36573/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 0,2, true⟩, [71, 93, 13, 31, 90, 89], ⟨27, false, (224503/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 0,3, true⟩, [72, 94, 14, 32, 133, 87, 86], ⟨37, false, (537317/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,9, false⟩, [73, 95, 15, 33, 61, 72], ⟨279, false, (265703/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,5, false⟩, [74, 96, 16, 34, 38, 105, 103], ⟨457, true, (65187/500000)⟩⟩]
def state9 : List Endpoint := [⟨457, true, (65187/500000)⟩, ⟨279, false, (265703/500000)⟩, ⟨37, false, (537317/1000000)⟩, ⟨27, false, (224503/500000)⟩, ⟨569, true, (36573/200000)⟩, ⟨346, true, (8167/50000)⟩, ⟨268, true, (146433/1000000)⟩, ⟨456, false, (575297/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨457, true, (65187/500000)⟩, ⟨279, false, (265703/500000)⟩, ⟨37, false, (537317/1000000)⟩, ⟨27, false, (224503/500000)⟩, ⟨569, true, (36573/200000)⟩, ⟨346, true, (8167/50000)⟩, ⟨456, false, (575297/1000000)⟩, ⟨479, false, (82239/200000)⟩, ⟨147, false, (195973/500000)⟩, ⟨679, true, (123393/1000000)⟩, ⟨478, true, (94937/1000000)⟩, ⟨678, true, (60399/500000)⟩, ⟨378, true, (75199/500000)⟩, ⟨278, true, (8513/40000)⟩, ⟨169, true, (19573/200000)⟩, ⟨156, true, (9687/50000)⟩, ⟨356, false, (561931/1000000)⟩, ⟨56, true, (172729/1000000)⟩, ⟨467, true, (104817/1000000)⟩, ⟨29, true, (4837/40000)⟩, ⟨78, true, (5241/40000)⟩, ⟨689, true, (319299/1000000)⟩, ⟨168, true, (154991/500000)⟩, ⟨389, true, (29037/100000)⟩, ⟨279, true, (302831/1000000)⟩, ⟨127, true, (302831/1000000)⟩, ⟨258, true, (86391/250000)⟩, ⟨235, true, (299507/1000000)⟩, ⟨18, true, (86467/250000)⟩, ⟨247, true, (80973/500000)⟩, ⟨46, true, (6337/62500)⟩, ⟨149, true, (99033/1000000)⟩, ⟨248, true, (27121/250000)⟩, ⟨189, true, (105789/1000000)⟩, ⟨139, true, (54909/500000)⟩, ⟨129, true, (48807/500000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨234, true, (108011/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5463177659/11000000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨125, false, (413764206491/500000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (374897/500000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨49, false, (209435824087/250000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨12, false, (102835371791/250000000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (324000163653/1375000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (25743655491/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109840076979/250000000000)⟩, ⟨345, true, (33147/250000)⟩, ⟨289, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 15, 16, 17, 18, 19, 20, 21, 23, 27, 28, 29, 30, 32, 34, 35, 36, 40, 41, 50, 56, 58, 59, 61, 62, 63, 64, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 97, 98, 99, 100, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 131, 132, 133, 134, 135] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [42, 60, 13, 25, 82, 31, 36], ⟨479, true, (20953/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 5,8, true⟩, [43, 61, 14, 26, 27, 64], ⟨578, true, (4911/50000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 8,9, false⟩, [44, 62, 15, 27, 78, 35], ⟨789, true, (51957/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [4, 12, 80, 81, 32, 85], ⟨246, true, (37449/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [5, 13, 81, 82, 17, 80], ⟨268, true, (158701/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,8, false⟩, [6, 14, 82, 83, 88, 17, 28], ⟨368, true, (68793/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [7, 15, 83, 84, 52, 14, 37], ⟨146, false, (619329/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [8, 16, 84, 85, 52, 14], ⟨469, false, (641331/1000000)⟩⟩]
def state10 : List Endpoint := [⟨469, false, (641331/1000000)⟩, ⟨146, false, (619329/1000000)⟩, ⟨368, true, (68793/500000)⟩, ⟨268, true, (158701/1000000)⟩, ⟨246, true, (37449/250000)⟩, ⟨789, true, (51957/500000)⟩, ⟨578, true, (4911/50000)⟩, ⟨479, true, (20953/125000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [49, 29, 85, 3, 102, 36, 96], ⟨16, true, (59923/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 1,8, false⟩, [50, 30, 86, 4, 51, 42], ⟨168, false, (577883/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [51, 7, 34, 23, 104, 38, 98], ⟨17, true, (90209/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [27, 72, 80, 82, 45, 73, 25], ⟨179, true, (24147/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [50, 9, 80, 24, 82, 34, 26], ⟨167, true, (24661/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [19, 74, 31, 13, 50, 40, 97], ⟨237, true, (133051/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,8, false⟩, [6, 23, 13, 32, 46, 9, 90], ⟨278, true, (217303/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 4,5, false⟩, [5, 26, 75, 2, 82, 81, 80], ⟨457, true, (130399/1000000)⟩⟩]
def state11 : List Endpoint := [⟨457, true, (130399/1000000)⟩, ⟨278, true, (217303/1000000)⟩, ⟨237, true, (133051/1000000)⟩, ⟨167, true, (24661/200000)⟩, ⟨179, true, (24147/250000)⟩, ⟨17, true, (90209/500000)⟩, ⟨168, false, (577883/1000000)⟩, ⟨16, true, (59923/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 54, [107, 70], ⟨58, true, (194839/500000)⟩⟩, ⟨.polynomial 55, [95, 35], ⟨124, true, (704667/1000000)⟩⟩, ⟨.polynomial 56, [96, 36], ⟨249, true, (704667/1000000)⟩⟩, ⟨.polynomial 57, [97, 30], ⟨128, true, (90081/125000)⟩⟩, ⟨.polynomial 58, [98, 31], ⟨289, true, (90081/125000)⟩⟩, ⟨.polynomial 59, [114, 51, 17], ⟨24, true, (86047/250000)⟩⟩, ⟨.polynomial 60, [115, 39, 103], ⟨25, true, (358729/1000000)⟩⟩, ⟨.polynomial 0, [116, 109, 18], ⟨28, true, (344701/1000000)⟩⟩]
def state12 : List Endpoint := [⟨28, true, (344701/1000000)⟩, ⟨25, true, (358729/1000000)⟩, ⟨24, true, (86047/250000)⟩, ⟨289, true, (90081/125000)⟩, ⟨128, true, (90081/125000)⟩, ⟨249, true, (704667/1000000)⟩, ⟨124, true, (704667/1000000)⟩, ⟨58, true, (194839/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 61, [114, 54, 29], ⟨34, true, (89433/250000)⟩⟩, ⟨.polynomial 62, [115, 16, 95], ⟨13, true, (152923/500000)⟩⟩, ⟨.polynomial 63, [116, 112, 20], ⟨38, true, (161793/500000)⟩⟩, ⟨.polynomial 64, [16, 47, 87], ⟨18, true, (404443/1000000)⟩⟩, ⟨.polynomial 65, [14, 108, 99], ⟨235, true, (319051/1000000)⟩⟩, ⟨.polynomial 66, [58, 109, 13], ⟨245, true, (77069/200000)⟩⟩, ⟨.polynomial 67, [111, 109, 45], ⟨125, true, (18987/50000)⟩⟩, ⟨.polynomial 68, [111, 16, 29], ⟨258, true, (408523/1000000)⟩⟩]
def state13 : List Endpoint := [⟨258, true, (408523/1000000)⟩, ⟨125, true, (18987/50000)⟩, ⟨245, true, (77069/200000)⟩, ⟨235, true, (319051/1000000)⟩, ⟨18, true, (404443/1000000)⟩, ⟨38, true, (161793/500000)⟩, ⟨13, true, (152923/500000)⟩, ⟨34, true, (89433/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨258, true, (408523/1000000)⟩, ⟨125, true, (18987/50000)⟩, ⟨245, true, (77069/200000)⟩, ⟨235, true, (319051/1000000)⟩, ⟨18, true, (404443/1000000)⟩, ⟨38, true, (161793/500000)⟩, ⟨13, true, (152923/500000)⟩, ⟨34, true, (89433/250000)⟩, ⟨28, true, (344701/1000000)⟩, ⟨25, true, (358729/1000000)⟩, ⟨24, true, (86047/250000)⟩, ⟨289, true, (90081/125000)⟩, ⟨128, true, (90081/125000)⟩, ⟨249, true, (704667/1000000)⟩, ⟨124, true, (704667/1000000)⟩, ⟨58, true, (194839/500000)⟩, ⟨457, true, (130399/1000000)⟩, ⟨278, true, (217303/1000000)⟩, ⟨167, true, (24661/200000)⟩, ⟨179, true, (24147/250000)⟩, ⟨17, true, (90209/500000)⟩, ⟨16, true, (59923/500000)⟩, ⟨146, false, (619329/1000000)⟩, ⟨479, true, (20953/125000)⟩, ⟨279, false, (265703/500000)⟩, ⟨37, false, (537317/1000000)⟩, ⟨27, false, (224503/500000)⟩, ⟨569, true, (36573/200000)⟩, ⟨456, false, (575297/1000000)⟩, ⟨679, true, (123393/1000000)⟩, ⟨478, true, (94937/1000000)⟩, ⟨678, true, (60399/500000)⟩, ⟨378, true, (75199/500000)⟩, ⟨356, false, (561931/1000000)⟩, ⟨467, true, (104817/1000000)⟩, ⟨29, true, (4837/40000)⟩, ⟨248, true, (27121/250000)⟩, ⟨189, true, (105789/1000000)⟩, ⟨129, true, (48807/500000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5463177659/11000000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨125, false, (413764206491/500000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (374897/500000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨49, false, (209435824087/250000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨12, false, (102835371791/250000000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (324000163653/1375000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (25743655491/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109840076979/250000000000)⟩, ⟨345, true, (33147/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 25, 31, 33, 34, 35, 36, 38, 41, 42, 43, 44, 48, 50, 51, 64, 65, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 69, [79, 75, 27], ⟨259, true, (73773/200000)⟩⟩, ⟨.polynomial 70, [78, 77, 19], ⟨127, true, (61861/200000)⟩⟩, ⟨.polynomial 71, [45, 19, 63], ⟨127, false, (527471/1000000)⟩⟩, ⟨.polynomial 72, [79, 78, 32], ⟨279, true, (309393/1000000)⟩⟩, ⟨.polynomial 73, [20, 38, 66], ⟨456, true, (41027/125000)⟩⟩, ⟨.polynomial 2, [87, 41, 85, 19, 48], ⟨234, true, (114351/1000000)⟩⟩, ⟨.polynomial 74, [83, 23, 18, 82, 3], ⟨268, true, (41343/250000)⟩⟩, ⟨.polynomial 75, [19, 82, 45, 0, 49], ⟨126, true, (94937/1000000)⟩⟩]
def state14 : List Endpoint := [⟨126, true, (94937/1000000)⟩, ⟨268, true, (41343/250000)⟩, ⟨234, true, (114351/1000000)⟩, ⟨456, true, (41027/125000)⟩, ⟨279, true, (309393/1000000)⟩, ⟨127, false, (527471/1000000)⟩, ⟨127, true, (61861/200000)⟩, ⟨259, true, (73773/200000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 5, [96, 80, 13, 82, 65], ⟨358, true, (131187/1000000)⟩⟩, ⟨.polynomial 6, [23, 75, 45, 76, 57], ⟨148, true, (57607/500000)⟩⟩, ⟨.polynomial 7, [46, 75, 23, 76, 58], ⟨489, true, (54799/500000)⟩⟩, ⟨.polynomial 76, [102, 48, 96, 23, 60], ⟨129, true, (51253/500000)⟩⟩, ⟨.polynomial 9, [18, 75, 97, 83, 63], ⟨139, true, (113657/1000000)⟩⟩, ⟨.polynomial 10, [25, 76, 1, 77, 58], ⟨189, true, (3443/31250)⟩⟩, ⟨.polynomial 77, [22, 0, 18, 25, 57], ⟨89, true, (393231/1000000)⟩⟩, ⟨.polynomial 12, [20, 81, 30, 87, 56], ⟨48, true, (133561/1000000)⟩⟩]
def state15 : List Endpoint := [⟨48, true, (133561/1000000)⟩, ⟨89, true, (393231/1000000)⟩, ⟨189, true, (3443/31250)⟩, ⟨139, true, (113657/1000000)⟩, ⟨129, true, (51253/500000)⟩, ⟨489, true, (54799/500000)⟩, ⟨148, true, (57607/500000)⟩, ⟨358, true, (131187/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 13, [96, 6, 28, 88, 56], ⟨248, true, (112659/1000000)⟩⟩, ⟨.polynomial 14, [30, 80, 5, 82, 61], ⟨149, true, (5049/50000)⟩⟩, ⟨.polynomial 15, [17, 7, 29, 83, 64], ⟨589, true, (6133/50000)⟩⟩, ⟨.polynomial 16, [22, 105, 89, 29, 97, 26, 73], ⟨237, true, (137609/1000000)⟩⟩, ⟨.polynomial 19, [34, 103, 10, 110, 3, 41, 63], ⟨46, true, (107129/1000000)⟩⟩, ⟨.polynomial 20, [11, 110, 33, 107, 4, 41, 68], ⟨78, true, (136721/1000000)⟩⟩, ⟨.polynomial 78, [103, 0, 98, 27, 2, 105, 80], ⟨367, true, (20497/200000)⟩⟩, ⟨.polynomial 79, [102, 8, 98, 38, 22, 106, 81], ⟨569, true, (9871/50000)⟩⟩]
def state16 : List Endpoint := [⟨569, true, (9871/50000)⟩, ⟨367, true, (20497/200000)⟩, ⟨78, true, (136721/1000000)⟩, ⟨46, true, (107129/1000000)⟩, ⟨237, true, (137609/1000000)⟩, ⟨589, true, (6133/50000)⟩, ⟨149, true, (5049/50000)⟩, ⟨248, true, (112659/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 21, [16, 2, 100, 28, 22, 107, 82], ⟨167, true, (73131/500000)⟩⟩, ⟨.polynomial 22, [101, 10, 21, 108, 100, 3, 83], ⟨679, true, (35967/250000)⟩⟩, ⟨.polynomial 23, [113, 26, 109, 29, 31, 105, 86], ⟨368, true, (70839/500000)⟩⟩, ⟨.polynomial 80, [113, 38, 57, 62, 11, 23, 73], ⟨78, true, (136789/1000000)⟩⟩, ⟨.polynomial 26, [89, 41, 58, 16, 18, 24, 70], ⟨147, true, (25323/200000)⟩⟩, ⟨.polynomial 28, [117, 59, 20, 115, 34, 45, 79], ⟨347, true, (140663/1000000)⟩⟩, ⟨.polynomial 29, [40, 91, 116, 42, 119, 20, 79], ⟨247, true, (174947/1000000)⟩⟩, ⟨.polynomial 30, [40, 92, 109, 35, 120, 95, 74], ⟨57, true, (163191/1000000)⟩⟩]
def state17 : List Endpoint := [⟨57, true, (163191/1000000)⟩, ⟨247, true, (174947/1000000)⟩, ⟨347, true, (140663/1000000)⟩, ⟨147, true, (25323/200000)⟩, ⟨78, true, (136789/1000000)⟩, ⟨368, true, (70839/500000)⟩, ⟨679, true, (35967/250000)⟩, ⟨167, true, (73131/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 81, [34, 93, 99, 49, 33, 62, 79], ⟨578, true, (114259/1000000)⟩⟩, ⟨.polynomial 33, [15, 50, 21, 63, 46, 94, 80], ⟨789, true, (55613/500000)⟩⟩, ⟨.polynomial 82, [125, 0, 38, 30, 42, 53, 77], ⟨79, true, (4029/20000)⟩⟩, ⟨.polynomial 34, [125, 118, 28], ⟨28, true, (87843/250000)⟩⟩, ⟨.polynomial 83, [123, 120, 13], ⟨37, true, (57697/200000)⟩⟩, ⟨.polynomial 35, [124, 120, 10], ⟨38, true, (163839/500000)⟩⟩, ⟨.polynomial 37, [6, 10, 5], ⟨58, true, (414239/1000000)⟩⟩, ⟨.polynomial 38, [59, 11, 100], ⟨18, true, (410207/1000000)⟩⟩]
def state18 : List Endpoint := [⟨18, true, (410207/1000000)⟩, ⟨58, true, (414239/1000000)⟩, ⟨38, true, (163839/500000)⟩, ⟨37, true, (57697/200000)⟩, ⟨28, true, (87843/250000)⟩, ⟨79, true, (4029/20000)⟩, ⟨789, true, (55613/500000)⟩, ⟨578, true, (114259/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨18, true, (410207/1000000)⟩, ⟨58, true, (414239/1000000)⟩, ⟨38, true, (163839/500000)⟩, ⟨37, true, (57697/200000)⟩, ⟨28, true, (87843/250000)⟩, ⟨79, true, (4029/20000)⟩, ⟨789, true, (55613/500000)⟩, ⟨578, true, (114259/1000000)⟩, ⟨57, true, (163191/1000000)⟩, ⟨247, true, (174947/1000000)⟩, ⟨347, true, (140663/1000000)⟩, ⟨147, true, (25323/200000)⟩, ⟨78, true, (136789/1000000)⟩, ⟨679, true, (35967/250000)⟩, ⟨167, true, (73131/500000)⟩, ⟨569, true, (9871/50000)⟩, ⟨367, true, (20497/200000)⟩, ⟨46, true, (107129/1000000)⟩, ⟨237, true, (137609/1000000)⟩, ⟨589, true, (6133/50000)⟩, ⟨149, true, (5049/50000)⟩, ⟨248, true, (112659/1000000)⟩, ⟨48, true, (133561/1000000)⟩, ⟨189, true, (3443/31250)⟩, ⟨139, true, (113657/1000000)⟩, ⟨129, true, (51253/500000)⟩, ⟨489, true, (54799/500000)⟩, ⟨358, true, (131187/1000000)⟩, ⟨126, true, (94937/1000000)⟩, ⟨268, true, (41343/250000)⟩, ⟨234, true, (114351/1000000)⟩, ⟨456, true, (41027/125000)⟩, ⟨127, false, (527471/1000000)⟩, ⟨289, true, (90081/125000)⟩, ⟨128, true, (90081/125000)⟩, ⟨249, true, (704667/1000000)⟩, ⟨457, true, (130399/1000000)⟩, ⟨17, true, (90209/500000)⟩, ⟨146, false, (619329/1000000)⟩, ⟨479, true, (20953/125000)⟩, ⟨279, false, (265703/500000)⟩, ⟨37, false, (537317/1000000)⟩, ⟨27, false, (224503/500000)⟩, ⟨456, false, (575297/1000000)⟩, ⟨478, true, (94937/1000000)⟩, ⟨678, true, (60399/500000)⟩, ⟨378, true, (75199/500000)⟩, ⟨356, false, (561931/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5463177659/11000000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨125, false, (413764206491/500000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (374897/500000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨49, false, (209435824087/250000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨12, false, (102835371791/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (324000163653/1375000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109840076979/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 33, 34, 35, 37, 51, 52, 53, 56, 60, 62, 63, 64, 65, 66, 68, 70, 71, 72, 73, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 115, 116, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 84, [12, 5, 6], ⟨89, true, (89893/200000)⟩⟩, ⟨.polynomial 39, [19, 84, 78], ⟨235, true, (323609/1000000)⟩⟩, ⟨.polynomial 40, [11, 85, 38], ⟨245, true, (199173/500000)⟩⟩, ⟨.polynomial 42, [87, 84, 18], ⟨259, true, (19171/50000)⟩⟩, ⟨.polynomial 44, [32, 86, 18], ⟨127, true, (334199/1000000)⟩⟩, ⟨.polynomial 45, [87, 86, 18], ⟨279, true, (82467/250000)⟩⟩, ⟨.polynomial 47, [52, 81, 12], ⟨389, true, (5541/15625)⟩⟩, ⟨.polynomial 49, [21, 76, 52], ⟨168, true, (18003/50000)⟩⟩]
def state19 : List Endpoint := [⟨168, true, (18003/50000)⟩, ⟨389, true, (5541/15625)⟩, ⟨279, true, (82467/250000)⟩, ⟨127, true, (334199/1000000)⟩, ⟨259, true, (19171/50000)⟩, ⟨245, true, (199173/500000)⟩, ⟨235, true, (323609/1000000)⟩, ⟨89, true, (89893/200000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 50, [53, 21, 14], ⟨689, true, (93973/250000)⟩⟩, ⟨.polynomial 52, [102, 49], ⟨29, true, (134071/1000000)⟩⟩, ⟨.polynomial 85, [12, 51], ⟨378, true, (155569/1000000)⟩⟩, ⟨.polynomial 86, [42, 58], ⟨345, true, (147927/1000000)⟩⟩, ⟨.polynomial 87, [43, 50], ⟨145, true, (16189/125000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [55, 95, 101, 107, 15, 98, 2], ⟨368, true, (154567/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [56, 96, 102, 108, 36, 35, 58], ⟨468, true, (106607/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [82, 44, 102, 109, 105, 24, 59], ⟨467, true, (53689/500000)⟩⟩]
def state20 : List Endpoint := [⟨467, true, (53689/500000)⟩, ⟨468, true, (106607/1000000)⟩, ⟨368, true, (154567/1000000)⟩, ⟨145, true, (16189/125000)⟩, ⟨345, true, (147927/1000000)⟩, ⟨378, true, (155569/1000000)⟩, ⟨29, true, (134071/1000000)⟩, ⟨689, true, (93973/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [81, 93, 24, 19, 38, 95, 90], ⟨478, true, (24337/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [81, 3, 104, 108, 109, 18], ⟨56, true, (45533/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [82, 4, 105, 109, 83, 45], ⟨356, false, (112149/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [83, 5, 106, 110, 108, 43, 42], ⟨169, true, (99217/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [82, 31, 57, 110, 24, 41, 54], ⟨278, true, (11419/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [83, 32, 58, 111, 108, 6, 13], ⟨678, true, (64699/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [83, 61, 27, 112, 24, 101, 15], ⟨378, true, (169/1000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,1, true⟩, [78, 62, 17, 32, 79, 43], ⟨147, false, (350141/1000000)⟩⟩]
def state21 : List Endpoint := [⟨147, false, (350141/1000000)⟩, ⟨378, true, (169/1000)⟩, ⟨678, true, (64699/500000)⟩, ⟨278, true, (11419/50000)⟩, ⟨169, true, (99217/1000000)⟩, ⟨356, false, (112149/200000)⟩, ⟨56, true, (45533/250000)⟩, ⟨478, true, (24337/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 2,8, false⟩, [56, 38, 106, 52, 58, 3], ⟨268, true, (42041/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [57, 39, 107, 53, 55, 105, 35], ⟨346, true, (17639/100000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [78, 18, 1, 54, 22, 97, 45], ⟨569, true, (110589/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 0,2, true⟩, [79, 96, 6, 22, 95, 94], ⟨27, false, (44657/100000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 0,8, true⟩, [80, 97, 7, 23, 32, 86], ⟨78, false, (328453/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,9, false⟩, [81, 98, 8, 24, 54, 80], ⟨279, false, (127999/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,5, false⟩, [82, 99, 9, 25, 27, 17, 104], ⟨457, true, (136849/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [83, 100, 10, 26, 66, 51, 57], ⟨479, true, (21429/125000)⟩⟩]
def state22 : List Endpoint := [⟨479, true, (21429/125000)⟩, ⟨457, true, (136849/1000000)⟩, ⟨279, false, (127999/250000)⟩, ⟨78, false, (328453/1000000)⟩, ⟨27, false, (44657/100000)⟩, ⟨569, true, (110589/500000)⟩, ⟨346, true, (17639/100000)⟩, ⟨268, true, (42041/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨479, true, (21429/125000)⟩, ⟨457, true, (136849/1000000)⟩, ⟨279, false, (127999/250000)⟩, ⟨78, false, (328453/1000000)⟩, ⟨27, false, (44657/100000)⟩, ⟨569, true, (110589/500000)⟩, ⟨346, true, (17639/100000)⟩, ⟨147, false, (350141/1000000)⟩, ⟨378, true, (169/1000)⟩, ⟨678, true, (64699/500000)⟩, ⟨278, true, (11419/50000)⟩, ⟨169, true, (99217/1000000)⟩, ⟨356, false, (112149/200000)⟩, ⟨56, true, (45533/250000)⟩, ⟨478, true, (24337/250000)⟩, ⟨467, true, (53689/500000)⟩, ⟨368, true, (154567/1000000)⟩, ⟨145, true, (16189/125000)⟩, ⟨345, true, (147927/1000000)⟩, ⟨29, true, (134071/1000000)⟩, ⟨689, true, (93973/250000)⟩, ⟨279, true, (82467/250000)⟩, ⟨235, true, (323609/1000000)⟩, ⟨89, true, (89893/200000)⟩, ⟨18, true, (410207/1000000)⟩, ⟨58, true, (414239/1000000)⟩, ⟨37, true, (57697/200000)⟩, ⟨789, true, (55613/500000)⟩, ⟨578, true, (114259/1000000)⟩, ⟨57, true, (163191/1000000)⟩, ⟨247, true, (174947/1000000)⟩, ⟨147, true, (25323/200000)⟩, ⟨78, true, (136789/1000000)⟩, ⟨679, true, (35967/250000)⟩, ⟨167, true, (73131/500000)⟩, ⟨367, true, (20497/200000)⟩, ⟨46, true, (107129/1000000)⟩, ⟨149, true, (5049/50000)⟩, ⟨248, true, (112659/1000000)⟩, ⟨189, true, (3443/31250)⟩, ⟨139, true, (113657/1000000)⟩, ⟨129, true, (51253/500000)⟩, ⟨234, true, (114351/1000000)⟩, ⟨456, true, (41027/125000)⟩, ⟨289, true, (90081/125000)⟩, ⟨128, true, (90081/125000)⟩, ⟨249, true, (704667/1000000)⟩, ⟨456, false, (575297/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5463177659/11000000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨125, false, (413764206491/500000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (374897/500000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨49, false, (209435824087/250000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨12, false, (102835371791/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (324000163653/1375000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109840076979/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 26, 30, 31, 32, 33, 35, 38, 39, 40, 41, 43, 44, 45, 46, 48, 49, 52, 53, 55, 56, 57, 62, 63, 65, 66, 67, 75, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [2, 33, 81, 82, 30, 46], ⟨246, true, (79887/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [3, 34, 82, 83, 11, 45], ⟨268, true, (172383/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [4, 35, 83, 84, 58, 9, 39], ⟨146, false, (9402/15625)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [54, 23, 84, 1, 98, 27, 92], ⟨16, true, (126677/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,1, true⟩, [55, 24, 85, 2, 49, 45], ⟨126, true, (96681/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 1,8, false⟩, [56, 25, 86, 3, 57, 44], ⟨168, false, (281141/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [57, 33, 27, 16, 101, 30, 95], ⟨17, true, (212451/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [19, 77, 42, 84, 47, 78, 18], ⟨179, true, (97457/1000000)⟩⟩]
def state23 : List Endpoint := [⟨179, true, (97457/1000000)⟩, ⟨17, true, (212451/1000000)⟩, ⟨168, false, (281141/500000)⟩, ⟨126, true, (96681/1000000)⟩, ⟨16, true, (126677/1000000)⟩, ⟨146, false, (9402/15625)⟩, ⟨268, true, (172383/1000000)⟩, ⟨246, true, (79887/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [55, 78, 23, 9, 50, 30, 94], ⟨237, true, (69747/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,8, false⟩, [6, 43, 24, 40, 47, 54, 7], ⟨278, true, (233721/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 4,5, false⟩, [4, 19, 79, 44, 27, 53, 84], ⟨457, true, (70153/500000)⟩⟩, ⟨.polynomial 55, [93, 26], ⟨124, true, (176807/250000)⟩⟩, ⟨.polynomial 56, [94, 27], ⟨249, true, (176807/250000)⟩⟩, ⟨.polynomial 57, [95, 22], ⟨128, true, (22789/31250)⟩⟩, ⟨.polynomial 58, [96, 23], ⟨289, true, (22789/31250)⟩⟩, ⟨.polynomial 59, [109, 51, 14], ⟨24, true, (359903/1000000)⟩⟩]
def state24 : List Endpoint := [⟨24, true, (359903/1000000)⟩, ⟨289, true, (22789/31250)⟩, ⟨128, true, (22789/31250)⟩, ⟨249, true, (176807/250000)⟩, ⟨124, true, (176807/250000)⟩, ⟨457, true, (70153/500000)⟩, ⟨278, true, (233721/1000000)⟩, ⟨237, true, (69747/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 60, [110, 29, 100], ⟨25, true, (92033/250000)⟩⟩, ⟨.polynomial 0, [111, 104, 15], ⟨28, true, (358383/1000000)⟩⟩, ⟨.polynomial 61, [109, 54, 24], ⟨34, true, (376519/1000000)⟩⟩, ⟨.polynomial 62, [110, 15, 95], ⟨13, true, (312677/1000000)⟩⟩, ⟨.polynomial 63, [111, 107, 36], ⟨38, true, (340567/1000000)⟩⟩, ⟨.polynomial 64, [14, 53, 90], ⟨18, true, (1382/3125)⟩⟩, ⟨.polynomial 65, [13, 105, 99], ⟨235, true, (162747/500000)⟩⟩, ⟨.polynomial 88, [109, 18, 99], ⟨123, true, (282681/1000000)⟩⟩]
def state25 : List Endpoint := [⟨123, true, (282681/1000000)⟩, ⟨235, true, (162747/500000)⟩, ⟨18, true, (1382/3125)⟩, ⟨38, true, (340567/1000000)⟩, ⟨13, true, (312677/1000000)⟩, ⟨34, true, (376519/1000000)⟩, ⟨28, true, (358383/1000000)⟩, ⟨25, true, (92033/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 66, [54, 107, 13], ⟨245, true, (408253/1000000)⟩⟩, ⟨.polynomial 69, [109, 106, 30], ⟨259, true, (203589/500000)⟩⟩, ⟨.polynomial 70, [21, 108, 60], ⟨127, true, (335943/1000000)⟩⟩, ⟨.polynomial 71, [79, 17, 96], ⟨127, false, (511053/1000000)⟩⟩, ⟨.polynomial 73, [17, 43, 98], ⟨456, true, (85171/250000)⟩⟩, ⟨.polynomial 89, [99, 57, 38], ⟨568, true, (336657/1000000)⟩⟩, ⟨.polynomial 90, [64, 99, 39], ⟨168, true, (18433/50000)⟩⟩, ⟨.polynomial 2, [7, 69, 116, 19, 83], ⟨234, true, (116521/1000000)⟩⟩]
def state26 : List Endpoint := [⟨234, true, (116521/1000000)⟩, ⟨168, true, (18433/50000)⟩, ⟨568, true, (336657/1000000)⟩, ⟨456, true, (85171/250000)⟩, ⟨127, false, (511053/1000000)⟩, ⟨127, true, (335943/1000000)⟩, ⟨259, true, (203589/500000)⟩, ⟨245, true, (408253/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨234, true, (116521/1000000)⟩, ⟨168, true, (18433/50000)⟩, ⟨568, true, (336657/1000000)⟩, ⟨456, true, (85171/250000)⟩, ⟨127, false, (511053/1000000)⟩, ⟨127, true, (335943/1000000)⟩, ⟨259, true, (203589/500000)⟩, ⟨245, true, (408253/1000000)⟩, ⟨235, true, (162747/500000)⟩, ⟨18, true, (1382/3125)⟩, ⟨38, true, (340567/1000000)⟩, ⟨13, true, (312677/1000000)⟩, ⟨34, true, (376519/1000000)⟩, ⟨28, true, (358383/1000000)⟩, ⟨25, true, (92033/250000)⟩, ⟨24, true, (359903/1000000)⟩, ⟨289, true, (22789/31250)⟩, ⟨128, true, (22789/31250)⟩, ⟨249, true, (176807/250000)⟩, ⟨124, true, (176807/250000)⟩, ⟨457, true, (70153/500000)⟩, ⟨278, true, (233721/1000000)⟩, ⟨179, true, (97457/1000000)⟩, ⟨17, true, (212451/1000000)⟩, ⟨168, false, (281141/500000)⟩, ⟨126, true, (96681/1000000)⟩, ⟨16, true, (126677/1000000)⟩, ⟨146, false, (9402/15625)⟩, ⟨479, true, (21429/125000)⟩, ⟨279, false, (127999/250000)⟩, ⟨78, false, (328453/1000000)⟩, ⟨27, false, (44657/100000)⟩, ⟨378, true, (169/1000)⟩, ⟨678, true, (64699/500000)⟩, ⟨478, true, (24337/250000)⟩, ⟨467, true, (53689/500000)⟩, ⟨145, true, (16189/125000)⟩, ⟨345, true, (147927/1000000)⟩, ⟨29, true, (134071/1000000)⟩, ⟨279, true, (82467/250000)⟩, ⟨89, true, (89893/200000)⟩, ⟨58, true, (414239/1000000)⟩, ⟨37, true, (57697/200000)⟩, ⟨57, true, (163191/1000000)⟩, ⟨247, true, (174947/1000000)⟩, ⟨248, true, (112659/1000000)⟩, ⟨189, true, (3443/31250)⟩, ⟨129, true, (51253/500000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5463177659/11000000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨125, false, (413764206491/500000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (374897/500000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨49, false, (209435824087/250000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨12, false, (102835371791/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (324000163653/1375000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109840076979/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 32, 34, 35, 36, 40, 41, 46, 47, 49, 50, 51, 53, 55, 57, 58, 61, 62, 70, 71, 73, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 91, [19, 82, 44, 25, 4], ⟨246, true, (32359/200000)⟩⟩, ⟨.polynomial 74, [26, 22, 18, 83, 5], ⟨268, true, (176921/1000000)⟩⟩, ⟨.polynomial 75, [19, 83, 49, 0, 53], ⟨126, true, (157/1600)⟩⟩, ⟨.polynomial 5, [95, 82, 13, 40, 69], ⟨358, true, (70157/500000)⟩⟩, ⟨.polynomial 6, [23, 78, 49, 40, 61], ⟨148, true, (116467/1000000)⟩⟩, ⟨.polynomial 7, [50, 78, 23, 79, 62], ⟨489, true, (55253/500000)⟩⟩, ⟨.polynomial 76, [101, 52, 95, 23, 64], ⟨129, true, (104117/1000000)⟩⟩, ⟨.polynomial 9, [18, 78, 96, 85, 67], ⟨139, true, (57317/500000)⟩⟩]
def state27 : List Endpoint := [⟨139, true, (57317/500000)⟩, ⟨129, true, (104117/1000000)⟩, ⟨489, true, (55253/500000)⟩, ⟨148, true, (116467/1000000)⟩, ⟨358, true, (70157/500000)⟩, ⟨126, true, (157/1600)⟩, ⟨268, true, (176921/1000000)⟩, ⟨246, true, (32359/200000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 10, [25, 79, 1, 80, 62], ⟨189, true, (55801/500000)⟩⟩, ⟨.polynomial 12, [19, 83, 50, 88, 59], ⟨48, true, (7067/50000)⟩⟩, ⟨.polynomial 13, [95, 5, 27, 89, 59], ⟨248, true, (113987/1000000)⟩⟩, ⟨.polynomial 92, [32, 2, 27, 80, 63], ⟨789, true, (112087/1000000)⟩⟩, ⟨.polynomial 14, [30, 83, 5, 85, 65], ⟨149, true, (50751/500000)⟩⟩, ⟨.polynomial 15, [19, 7, 29, 86, 68], ⟨589, true, (128789/1000000)⟩⟩, ⟨.polynomial 16, [22, 104, 91, 29, 97, 26, 77], ⟨237, true, (143127/1000000)⟩⟩, ⟨.polynomial 19, [34, 102, 10, 109, 4, 41, 67], ⟨46, true, (1698/15625)⟩⟩]
def state28 : List Endpoint := [⟨46, true, (1698/15625)⟩, ⟨237, true, (143127/1000000)⟩, ⟨589, true, (128789/1000000)⟩, ⟨149, true, (50751/500000)⟩, ⟨789, true, (112087/1000000)⟩, ⟨248, true, (113987/1000000)⟩, ⟨48, true, (7067/50000)⟩, ⟨189, true, (55801/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 20, [11, 109, 33, 106, 5, 39, 72], ⟨78, true, (142489/1000000)⟩⟩, ⟨.polynomial 93, [91, 59, 13, 107, 96, 60, 47], ⟨345, true, (167619/1000000)⟩⟩, ⟨.polynomial 78, [104, 1, 100, 28, 3, 105, 85], ⟨367, true, (107331/1000000)⟩⟩, ⟨.polynomial 21, [16, 2, 101, 28, 24, 106, 86], ⟨167, true, (159153/1000000)⟩⟩, ⟨.polynomial 22, [102, 60, 59, 107, 101, 3, 87], ⟨679, true, (31601/200000)⟩⟩, ⟨.polynomial 25, [43, 106, 96, 38, 13, 42, 72], ⟨137, true, (23671/200000)⟩⟩, ⟨.polynomial 80, [112, 38, 56, 60, 12, 61, 77], ⟨78, true, (145547/1000000)⟩⟩, ⟨.polynomial 26, [92, 41, 57, 16, 18, 62, 74], ⟨147, true, (130513/1000000)⟩⟩]
def state29 : List Endpoint := [⟨147, true, (130513/1000000)⟩, ⟨78, true, (145547/1000000)⟩, ⟨137, true, (23671/200000)⟩, ⟨679, true, (31601/200000)⟩, ⟨167, true, (159153/1000000)⟩, ⟨367, true, (107331/1000000)⟩, ⟨345, true, (167619/1000000)⟩, ⟨78, true, (142489/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 94, [25, 30, 26, 17, 96, 105, 75], ⟨156, true, (47279/200000)⟩⟩, ⟨.polynomial 28, [117, 59, 21, 115, 35, 45, 84], ⟨347, true, (150147/1000000)⟩⟩, ⟨.polynomial 30, [40, 95, 109, 35, 119, 98, 78], ⟨57, true, (168431/1000000)⟩⟩, ⟨.polynomial 95, [26, 96, 62, 44, 109, 22, 51], ⟨247, true, (185287/1000000)⟩⟩, ⟨.polynomial 96, [35, 16, 101, 49, 34, 62, 83], ⟨578, true, (61151/500000)⟩⟩, ⟨.polynomial 33, [16, 50, 22, 63, 47, 98, 85], ⟨789, true, (56999/500000)⟩⟩, ⟨.polynomial 82, [125, 0, 39, 69, 43, 52, 82], ⟨79, true, (114237/500000)⟩⟩, ⟨.polynomial 34, [125, 118, 29], ⟨28, true, (362921/1000000)⟩⟩]
def state30 : List Endpoint := [⟨28, true, (362921/1000000)⟩, ⟨79, true, (114237/500000)⟩, ⟨789, true, (56999/500000)⟩, ⟨578, true, (61151/500000)⟩, ⟨247, true, (185287/1000000)⟩, ⟨57, true, (168431/1000000)⟩, ⟨347, true, (150147/1000000)⟩, ⟨156, true, (47279/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨28, true, (362921/1000000)⟩, ⟨79, true, (114237/500000)⟩, ⟨789, true, (56999/500000)⟩, ⟨578, true, (61151/500000)⟩, ⟨247, true, (185287/1000000)⟩, ⟨57, true, (168431/1000000)⟩, ⟨347, true, (150147/1000000)⟩, ⟨156, true, (47279/200000)⟩, ⟨147, true, (130513/1000000)⟩, ⟨78, true, (145547/1000000)⟩, ⟨137, true, (23671/200000)⟩, ⟨679, true, (31601/200000)⟩, ⟨167, true, (159153/1000000)⟩, ⟨367, true, (107331/1000000)⟩, ⟨345, true, (167619/1000000)⟩, ⟨46, true, (1698/15625)⟩, ⟨237, true, (143127/1000000)⟩, ⟨589, true, (128789/1000000)⟩, ⟨149, true, (50751/500000)⟩, ⟨248, true, (113987/1000000)⟩, ⟨48, true, (7067/50000)⟩, ⟨189, true, (55801/500000)⟩, ⟨139, true, (57317/500000)⟩, ⟨129, true, (104117/1000000)⟩, ⟨489, true, (55253/500000)⟩, ⟨358, true, (70157/500000)⟩, ⟨126, true, (157/1600)⟩, ⟨268, true, (176921/1000000)⟩, ⟨234, true, (116521/1000000)⟩, ⟨456, true, (85171/250000)⟩, ⟨127, false, (511053/1000000)⟩, ⟨259, true, (203589/500000)⟩, ⟨38, true, (340567/1000000)⟩, ⟨128, true, (22789/31250)⟩, ⟨249, true, (176807/250000)⟩, ⟨124, true, (176807/250000)⟩, ⟨278, true, (233721/1000000)⟩, ⟨17, true, (212451/1000000)⟩, ⟨146, false, (9402/15625)⟩, ⟨479, true, (21429/125000)⟩, ⟨279, false, (127999/250000)⟩, ⟨27, false, (44657/100000)⟩, ⟨378, true, (169/1000)⟩, ⟨678, true, (64699/500000)⟩, ⟨478, true, (24337/250000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5463177659/11000000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨125, false, (413764206491/500000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (374897/500000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨49, false, (209435824087/250000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨12, false, (102835371791/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (324000163653/1375000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109840076979/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 28, 29, 30, 32, 35, 36, 38, 42, 49, 50, 51, 53, 55, 59, 60, 61, 63, 64, 65, 66, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 83, [88, 85, 13], ⟨37, true, (293331/1000000)⟩⟩, ⟨.polynomial 37, [6, 10, 4], ⟨58, true, (10907/25000)⟩⟩, ⟨.polynomial 38, [39, 11, 68], ⟨18, true, (225499/500000)⟩⟩, ⟨.polynomial 84, [12, 4, 5], ⟨89, true, (488019/1000000)⟩⟩, ⟨.polynomial 39, [20, 84, 78], ⟨235, true, (329127/1000000)⟩⟩, ⟨.polynomial 44, [31, 84, 17], ⟨127, true, (175139/500000)⟩⟩, ⟨.polynomial 97, [0, 55, 42], ⟨178, false, (10151/40000)⟩⟩, ⟨.polynomial 45, [86, 85, 18], ⟨279, true, (68801/200000)⟩⟩]
def state31 : List Endpoint := [⟨279, true, (68801/200000)⟩, ⟨178, false, (10151/40000)⟩, ⟨127, true, (175139/500000)⟩, ⟨235, true, (329127/1000000)⟩, ⟨89, true, (488019/1000000)⟩, ⟨18, true, (225499/500000)⟩, ⟨58, true, (10907/25000)⟩, ⟨37, true, (293331/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 46, [18, 50, 74], ⟨138, true, (76071/200000)⟩⟩, ⟨.polynomial 47, [51, 81, 11], ⟨389, true, (187999/500000)⟩⟩, ⟨.polynomial 49, [22, 76, 53], ⟨168, true, (381551/1000000)⟩⟩, ⟨.polynomial 50, [54, 22, 13], ⟨689, true, (401401/1000000)⟩⟩, ⟨.polynomial 52, [102, 52], ⟨29, true, (34841/250000)⟩⟩, ⟨.polynomial 87, [42, 51], ⟨145, true, (140293/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [55, 93, 99, 105, 46, 96, 56], ⟨368, true, (2506/15625)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [56, 94, 100, 106, 35, 34, 59], ⟨468, true, (54987/500000)⟩⟩]
def state32 : List Endpoint := [⟨468, true, (54987/500000)⟩, ⟨368, true, (2506/15625)⟩, ⟨145, true, (140293/1000000)⟩, ⟨29, true, (34841/250000)⟩, ⟨689, true, (401401/1000000)⟩, ⟨168, true, (381551/1000000)⟩, ⟨389, true, (187999/500000)⟩, ⟨138, true, (76071/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [80, 43, 100, 107, 103, 20, 60], ⟨467, true, (109563/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [79, 91, 22, 16, 37, 93, 88], ⟨478, true, (49091/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [79, 3, 102, 106, 107, 16], ⟨56, true, (92877/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [80, 4, 103, 107, 81, 44], ⟨356, false, (111849/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [81, 5, 104, 108, 106, 42, 41], ⟨169, true, (24903/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [80, 29, 58, 108, 105, 5, 10], ⟨678, true, (133599/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [80, 61, 23, 109, 54, 98, 12], ⟨378, true, (175077/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,1, true⟩, [75, 62, 15, 27, 76, 41], ⟨147, false, (162209/500000)⟩⟩]
def state33 : List Endpoint := [⟨147, false, (162209/500000)⟩, ⟨378, true, (175077/1000000)⟩, ⟨678, true, (133599/1000000)⟩, ⟨169, true, (24903/250000)⟩, ⟨356, false, (111849/200000)⟩, ⟨56, true, (92877/500000)⟩, ⟨478, true, (49091/500000)⟩, ⟨467, true, (109563/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [54, 36, 103, 50, 59, 28], ⟨246, true, (6571/40000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,8, false⟩, [55, 37, 104, 51, 58, 61], ⟨268, true, (88791/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [56, 38, 105, 52, 54, 103, 32], ⟨346, true, (90863/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [57, 39, 106, 53, 109, 18, 4], ⟨368, true, (161051/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [77, 17, 2, 54, 59, 96, 45], ⟨569, true, (240279/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 0,2, true⟩, [78, 95, 65, 23, 94, 93], ⟨27, false, (445733/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 0,8, true⟩, [79, 96, 66, 24, 30, 85], ⟨78, false, (15639/50000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,9, false⟩, [80, 97, 67, 25, 54, 79], ⟨279, false, (126327/250000)⟩⟩]
def state34 : List Endpoint := [⟨279, false, (126327/250000)⟩, ⟨78, false, (15639/50000)⟩, ⟨27, false, (445733/1000000)⟩, ⟨569, true, (240279/1000000)⟩, ⟨368, true, (161051/1000000)⟩, ⟨346, true, (90863/500000)⟩, ⟨268, true, (88791/500000)⟩, ⟨246, true, (6571/40000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [81, 98, 68, 26, 66, 50, 56], ⟨479, true, (172507/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [1, 44, 111, 112, 86, 9, 51], ⟨146, false, (118659/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 1,8, false⟩, [2, 45, 112, 113, 83, 27, 55], ⟨168, false, (277781/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [83, 23, 113, 9, 127, 32, 121], ⟨16, true, (131007/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,1, true⟩, [84, 24, 114, 10, 69, 59], ⟨126, true, (98529/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [85, 39, 29, 73, 129, 34, 123], ⟨17, true, (23359/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [18, 105, 51, 112, 60, 106, 17], ⟨179, true, (97697/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,8, false⟩, [5, 51, 22, 47, 58, 72, 13], ⟨278, true, (60399/250000)⟩⟩]
def state35 : List Endpoint := [⟨278, true, (60399/250000)⟩, ⟨179, true, (97697/1000000)⟩, ⟨17, true, (23359/100000)⟩, ⟨126, true, (98529/1000000)⟩, ⟨16, true, (131007/1000000)⟩, ⟨168, false, (277781/500000)⟩, ⟨146, false, (118659/200000)⟩, ⟨479, true, (172507/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨278, true, (60399/250000)⟩, ⟨179, true, (97697/1000000)⟩, ⟨17, true, (23359/100000)⟩, ⟨126, true, (98529/1000000)⟩, ⟨16, true, (131007/1000000)⟩, ⟨168, false, (277781/500000)⟩, ⟨146, false, (118659/200000)⟩, ⟨479, true, (172507/1000000)⟩, ⟨279, false, (126327/250000)⟩, ⟨78, false, (15639/50000)⟩, ⟨27, false, (445733/1000000)⟩, ⟨569, true, (240279/1000000)⟩, ⟨368, true, (161051/1000000)⟩, ⟨346, true, (90863/500000)⟩, ⟨268, true, (88791/500000)⟩, ⟨246, true, (6571/40000)⟩, ⟨378, true, (175077/1000000)⟩, ⟨678, true, (133599/1000000)⟩, ⟨169, true, (24903/250000)⟩, ⟨56, true, (92877/500000)⟩, ⟨478, true, (49091/500000)⟩, ⟨467, true, (109563/1000000)⟩, ⟨145, true, (140293/1000000)⟩, ⟨29, true, (34841/250000)⟩, ⟨279, true, (68801/200000)⟩, ⟨235, true, (329127/1000000)⟩, ⟨89, true, (488019/1000000)⟩, ⟨58, true, (10907/25000)⟩, ⟨37, true, (293331/1000000)⟩, ⟨578, true, (61151/500000)⟩, ⟨247, true, (185287/1000000)⟩, ⟨57, true, (168431/1000000)⟩, ⟨156, true, (47279/200000)⟩, ⟨78, true, (145547/1000000)⟩, ⟨167, true, (159153/1000000)⟩, ⟨345, true, (167619/1000000)⟩, ⟨46, true, (1698/15625)⟩, ⟨248, true, (113987/1000000)⟩, ⟨189, true, (55801/500000)⟩, ⟨129, true, (104117/1000000)⟩, ⟨456, true, (85171/250000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5463177659/11000000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨125, false, (413764206491/500000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (374897/500000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨49, false, (209435824087/250000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨12, false, (102835371791/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (324000163653/1375000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109840076979/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 26, 27, 32, 35, 36, 38, 39, 43, 44, 45, 47, 49, 52, 54, 55, 59, 61, 63, 69, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(1,6,8), 7, 4,5, false⟩, [5, 17, 62, 34, 22, 40, 67], ⟨457, true, (72917/500000)⟩⟩, ⟨.polynomial 55, [76, 22], ⟨124, true, (709413/1000000)⟩⟩, ⟨.polynomial 56, [77, 23], ⟨249, true, (709413/1000000)⟩⟩, ⟨.polynomial 57, [78, 20], ⟨128, true, (733449/1000000)⟩⟩, ⟨.polynomial 58, [79, 21], ⟨289, true, (733449/1000000)⟩⟩, ⟨.polynomial 59, [92, 41, 20], ⟨24, true, (365947/1000000)⟩⟩, ⟨.polynomial 60, [93, 25, 83], ⟨25, true, (185877/500000)⟩⟩, ⟨.polynomial 0, [94, 87, 21], ⟨28, true, (181791/500000)⟩⟩]
def state36 : List Endpoint := [⟨28, true, (181791/500000)⟩, ⟨25, true, (185877/500000)⟩, ⟨24, true, (365947/1000000)⟩, ⟨289, true, (733449/1000000)⟩, ⟨128, true, (733449/1000000)⟩, ⟨249, true, (709413/1000000)⟩, ⟨124, true, (709413/1000000)⟩, ⟨457, true, (72917/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 61, [92, 44, 21], ⟨34, true, (191699/500000)⟩⟩, ⟨.polynomial 62, [93, 13, 78], ⟨13, true, (317007/1000000)⟩⟩, ⟨.polynomial 63, [94, 90, 22], ⟨38, true, (347051/1000000)⟩⟩, ⟨.polynomial 64, [13, 44, 73], ⟨18, true, (472137/1000000)⟩⟩, ⟨.polynomial 88, [91, 15, 81], ⟨123, true, (284529/1000000)⟩⟩, ⟨.polynomial 66, [43, 89, 12], ⟨245, true, (424121/1000000)⟩⟩, ⟨.polynomial 67, [91, 17, 46], ⟨125, true, (106981/250000)⟩⟩, ⟨.polynomial 68, [91, 15, 44], ⟨258, true, (228449/500000)⟩⟩]
def state37 : List Endpoint := [⟨258, true, (228449/500000)⟩, ⟨125, true, (106981/250000)⟩, ⟨245, true, (424121/1000000)⟩, ⟨123, true, (284529/1000000)⟩, ⟨18, true, (472137/1000000)⟩, ⟨38, true, (347051/1000000)⟩, ⟨13, true, (317007/1000000)⟩, ⟨34, true, (191699/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 69, [93, 90, 27], ⟨259, true, (426279/1000000)⟩⟩, ⟨.polynomial 70, [20, 92, 51], ⟨127, true, (175341/500000)⟩⟩, ⟨.polynomial 71, [63, 18, 80], ⟨127, false, (251589/500000)⟩⟩, ⟨.polynomial 73, [18, 40, 82], ⟨456, true, (348397/1000000)⟩⟩, ⟨.polynomial 90, [54, 82, 37], ⟨168, true, (48219/125000)⟩⟩, ⟨.polynomial 2, [8, 58, 99, 19, 66], ⟨234, true, (117463/1000000)⟩⟩, ⟨.polynomial 91, [20, 97, 52, 25, 3], ⟨246, true, (167399/1000000)⟩⟩, ⟨.polynomial 74, [26, 23, 19, 98, 4], ⟨268, true, (182867/1000000)⟩⟩]
def state38 : List Endpoint := [⟨268, true, (182867/1000000)⟩, ⟨246, true, (167399/1000000)⟩, ⟨234, true, (117463/1000000)⟩, ⟨168, true, (48219/125000)⟩, ⟨456, true, (348397/1000000)⟩, ⟨127, false, (251589/500000)⟩, ⟨127, true, (175341/500000)⟩, ⟨259, true, (426279/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 75, [20, 98, 63, 0, 68], ⟨126, true, (24901/250000)⟩⟩, ⟨.polynomial 5, [110, 97, 14, 60, 84], ⟨358, true, (14983/100000)⟩⟩, ⟨.polynomial 6, [24, 93, 63, 48, 76], ⟨148, true, (14849/125000)⟩⟩, ⟨.polynomial 7, [64, 93, 24, 94, 77], ⟨489, true, (5549/50000)⟩⟩, ⟨.polynomial 76, [116, 66, 110, 24, 79], ⟨129, true, (20963/200000)⟩⟩, ⟨.polynomial 9, [19, 93, 111, 100, 82], ⟨139, true, (115253/1000000)⟩⟩, ⟨.polynomial 10, [26, 94, 1, 95, 77], ⟨189, true, (7017/62500)⟩⟩, ⟨.polynomial 12, [20, 98, 58, 103, 74], ⟨48, true, (146681/1000000)⟩⟩]
def state39 : List Endpoint := [⟨48, true, (146681/1000000)⟩, ⟨189, true, (7017/62500)⟩, ⟨139, true, (115253/1000000)⟩, ⟨129, true, (20963/200000)⟩, ⟨489, true, (5549/50000)⟩, ⟨148, true, (14849/125000)⟩, ⟨358, true, (14983/100000)⟩, ⟨126, true, (24901/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 13, [110, 5, 28, 104, 74], ⟨248, true, (114867/1000000)⟩⟩, ⟨.polynomial 14, [30, 97, 4, 99, 79], ⟨149, true, (50931/500000)⟩⟩, ⟨.polynomial 15, [17, 6, 29, 100, 82], ⟨589, true, (211/1600)⟩⟩, ⟨.polynomial 16, [60, 118, 105, 29, 111, 26, 91], ⟨237, true, (145359/1000000)⟩⟩, ⟨.polynomial 19, [34, 116, 9, 123, 3, 40, 81], ⟨46, true, (1099/10000)⟩⟩, ⟨.polynomial 20, [10, 123, 33, 120, 4, 39, 86], ⟨78, true, (14667/100000)⟩⟩, ⟨.polynomial 93, [105, 66, 12, 121, 110, 69, 47], ⟨345, true, (90923/500000)⟩⟩, ⟨.polynomial 78, [118, 1, 114, 28, 3, 119, 99], ⟨367, true, (109541/1000000)⟩⟩]
def state40 : List Endpoint := [⟨367, true, (109541/1000000)⟩, ⟨345, true, (90923/500000)⟩, ⟨78, true, (14667/100000)⟩, ⟨46, true, (1099/10000)⟩, ⟨237, true, (145359/1000000)⟩, ⟨589, true, (211/1600)⟩, ⟨149, true, (50931/500000)⟩, ⟨248, true, (114867/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 21, [15, 2, 115, 28, 22, 120, 100], ⟨167, true, (4199/25000)⟩⟩, ⟨.polynomial 22, [116, 67, 65, 121, 115, 3, 101], ⟨679, true, (167753/1000000)⟩⟩, ⟨.polynomial 25, [43, 120, 110, 38, 12, 42, 86], ⟨137, true, (30007/250000)⟩⟩, ⟨.polynomial 80, [126, 38, 63, 66, 11, 67, 91], ⟨78, true, (37773/250000)⟩⟩, ⟨.polynomial 26, [106, 41, 64, 15, 17, 68, 88], ⟨147, true, (26743/200000)⟩⟩, ⟨.polynomial 28, [130, 65, 19, 128, 34, 44, 97], ⟨347, true, (77583/500000)⟩⟩, ⟨.polynomial 98, [30, 64, 11, 21, 29, 25, 90], ⟨156, true, (15917/62500)⟩⟩, ⟨.polynomial 30, [40, 109, 123, 35, 133, 112, 92], ⟨57, true, (21519/125000)⟩⟩]
def state41 : List Endpoint := [⟨57, true, (21519/125000)⟩, ⟨156, true, (15917/62500)⟩, ⟨347, true, (77583/500000)⟩, ⟨147, true, (26743/200000)⟩, ⟨78, true, (37773/250000)⟩, ⟨137, true, (30007/250000)⟩, ⟨679, true, (167753/1000000)⟩, ⟨167, true, (4199/25000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨57, true, (21519/125000)⟩, ⟨156, true, (15917/62500)⟩, ⟨347, true, (77583/500000)⟩, ⟨147, true, (26743/200000)⟩, ⟨78, true, (37773/250000)⟩, ⟨137, true, (30007/250000)⟩, ⟨679, true, (167753/1000000)⟩, ⟨167, true, (4199/25000)⟩, ⟨367, true, (109541/1000000)⟩, ⟨345, true, (90923/500000)⟩, ⟨46, true, (1099/10000)⟩, ⟨237, true, (145359/1000000)⟩, ⟨589, true, (211/1600)⟩, ⟨149, true, (50931/500000)⟩, ⟨248, true, (114867/1000000)⟩, ⟨48, true, (146681/1000000)⟩, ⟨189, true, (7017/62500)⟩, ⟨139, true, (115253/1000000)⟩, ⟨129, true, (20963/200000)⟩, ⟨489, true, (5549/50000)⟩, ⟨148, true, (14849/125000)⟩, ⟨358, true, (14983/100000)⟩, ⟨126, true, (24901/250000)⟩, ⟨268, true, (182867/1000000)⟩, ⟨246, true, (167399/1000000)⟩, ⟨234, true, (117463/1000000)⟩, ⟨456, true, (348397/1000000)⟩, ⟨127, false, (251589/500000)⟩, ⟨259, true, (426279/1000000)⟩, ⟨125, true, (106981/250000)⟩, ⟨245, true, (424121/1000000)⟩, ⟨18, true, (472137/1000000)⟩, ⟨38, true, (347051/1000000)⟩, ⟨28, true, (181791/500000)⟩, ⟨128, true, (733449/1000000)⟩, ⟨249, true, (709413/1000000)⟩, ⟨124, true, (709413/1000000)⟩, ⟨278, true, (60399/250000)⟩, ⟨179, true, (97697/1000000)⟩, ⟨17, true, (23359/100000)⟩, ⟨168, false, (277781/500000)⟩, ⟨146, false, (118659/200000)⟩, ⟨479, true, (172507/1000000)⟩, ⟨279, false, (126327/250000)⟩, ⟨27, false, (445733/1000000)⟩, ⟨378, true, (175077/1000000)⟩, ⟨678, true, (133599/1000000)⟩, ⟨478, true, (49091/500000)⟩, ⟨467, true, (109563/1000000)⟩, ⟨145, true, (140293/1000000)⟩, ⟨279, true, (68801/200000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5463177659/11000000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨125, false, (413764206491/500000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (374897/500000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨49, false, (209435824087/250000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨12, false, (102835371791/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (324000163653/1375000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109840076979/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 31, 33, 34, 36, 37, 40, 44, 45, 46, 48, 49, 50, 53, 54, 55, 56, 58, 64, 65, 68, 69, 70, 72, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 95, [24, 72, 48, 34, 85, 20, 40], ⟨247, true, (24069/125000)⟩⟩, ⟨.polynomial 81, [31, 73, 50, 38, 30, 48, 60], ⟨578, true, (65993/500000)⟩⟩, ⟨.polynomial 33, [15, 39, 20, 49, 37, 74, 61], ⟨789, true, (57711/500000)⟩⟩, ⟨.polynomial 82, [101, 0, 34, 53, 36, 41, 58], ⟨79, true, (249079/1000000)⟩⟩, ⟨.polynomial 83, [98, 95, 12], ⟨37, true, (295541/1000000)⟩⟩, ⟨.polynomial 37, [5, 9, 3], ⟨58, true, (45523/100000)⟩⟩, ⟨.polynomial 38, [45, 10, 78], ⟨18, true, (238841/500000)⟩⟩, ⟨.polynomial 84, [11, 3, 4], ⟨89, true, (515593/1000000)⟩⟩]
def state42 : List Endpoint := [⟨89, true, (515593/1000000)⟩, ⟨18, true, (238841/500000)⟩, ⟨58, true, (45523/100000)⟩, ⟨37, true, (295541/1000000)⟩, ⟨79, true, (249079/1000000)⟩, ⟨789, true, (57711/500000)⟩, ⟨578, true, (65993/500000)⟩, ⟨247, true, (24069/125000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 39, [19, 94, 88], ⟨235, true, (331359/1000000)⟩⟩, ⟨.polynomial 44, [31, 94, 16], ⟨127, true, (90141/250000)⟩⟩, ⟨.polynomial 97, [0, 65, 82], ⟨278, false, (38421/100000)⟩⟩, ⟨.polynomial 97, [1, 66, 48], ⟨178, false, (117807/500000)⟩⟩, ⟨.polynomial 45, [97, 96, 18], ⟨279, true, (353753/1000000)⟩⟩, ⟨.polynomial 46, [18, 58, 85], ⟨138, true, (77621/200000)⟩⟩, ⟨.polynomial 47, [59, 92, 11], ⟨389, true, (383499/1000000)⟩⟩, ⟨.polynomial 49, [22, 87, 61], ⟨168, true, (394559/1000000)⟩⟩]
def state43 : List Endpoint := [⟨168, true, (394559/1000000)⟩, ⟨389, true, (383499/1000000)⟩, ⟨138, true, (77621/200000)⟩, ⟨279, true, (353753/1000000)⟩, ⟨178, false, (117807/500000)⟩, ⟨278, false, (38421/100000)⟩, ⟨127, true, (90141/250000)⟩, ⟨235, true, (331359/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 50, [62, 22, 13], ⟨689, true, (208387/500000)⟩⟩, ⟨.polynomial 52, [113, 60], ⟨29, true, (35297/250000)⟩⟩, ⟨.polynomial 87, [44, 59], ⟨145, true, (73171/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [63, 104, 110, 116, 51, 107, 64], ⟨368, true, (163131/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [64, 105, 111, 117, 35, 34, 67], ⟨468, true, (55891/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [91, 44, 111, 118, 114, 20, 68], ⟨467, true, (110951/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [90, 102, 22, 17, 37, 104, 99], ⟨478, true, (19751/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [90, 3, 113, 117, 118, 17], ⟨56, true, (188869/1000000)⟩⟩]
def state44 : List Endpoint := [⟨56, true, (188869/1000000)⟩, ⟨478, true, (19751/200000)⟩, ⟨467, true, (110951/1000000)⟩, ⟨468, true, (55891/500000)⟩, ⟨368, true, (163131/1000000)⟩, ⟨145, true, (73171/500000)⟩, ⟨29, true, (35297/250000)⟩, ⟨689, true, (208387/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [91, 4, 114, 118, 92, 45], ⟨356, false, (557681/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [92, 5, 115, 119, 117, 42, 41], ⟨169, true, (6239/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [91, 29, 65, 119, 116, 5, 10], ⟨678, true, (68127/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [91, 69, 23, 120, 59, 109, 12], ⟨378, true, (88781/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,1, true⟩, [86, 70, 15, 27, 87, 41], ⟨147, false, (306523/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [87, 71, 16, 28, 87], ⟨479, false, (329667/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [57, 37, 115, 52, 66, 29], ⟨246, true, (169233/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,8, false⟩, [58, 38, 116, 53, 65, 68], ⟨268, true, (183383/1000000)⟩⟩]
def state45 : List Endpoint := [⟨268, true, (183383/1000000)⟩, ⟨246, true, (169233/1000000)⟩, ⟨479, false, (329667/1000000)⟩, ⟨147, false, (306523/1000000)⟩, ⟨378, true, (88781/500000)⟩, ⟨678, true, (68127/500000)⟩, ⟨169, true, (6239/62500)⟩, ⟨356, false, (557681/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨268, true, (183383/1000000)⟩, ⟨246, true, (169233/1000000)⟩, ⟨479, false, (329667/1000000)⟩, ⟨147, false, (306523/1000000)⟩, ⟨378, true, (88781/500000)⟩, ⟨678, true, (68127/500000)⟩, ⟨169, true, (6239/62500)⟩, ⟨356, false, (557681/1000000)⟩, ⟨56, true, (188869/1000000)⟩, ⟨478, true, (19751/200000)⟩, ⟨467, true, (110951/1000000)⟩, ⟨145, true, (73171/500000)⟩, ⟨29, true, (35297/250000)⟩, ⟨689, true, (208387/500000)⟩, ⟨168, true, (394559/1000000)⟩, ⟨138, true, (77621/200000)⟩, ⟨279, true, (353753/1000000)⟩, ⟨178, false, (117807/500000)⟩, ⟨278, false, (38421/100000)⟩, ⟨127, true, (90141/250000)⟩, ⟨235, true, (331359/1000000)⟩, ⟨89, true, (515593/1000000)⟩, ⟨18, true, (238841/500000)⟩, ⟨58, true, (45523/100000)⟩, ⟨789, true, (57711/500000)⟩, ⟨578, true, (65993/500000)⟩, ⟨247, true, (24069/125000)⟩, ⟨156, true, (15917/62500)⟩, ⟨347, true, (77583/500000)⟩, ⟨147, true, (26743/200000)⟩, ⟨78, true, (37773/250000)⟩, ⟨679, true, (167753/1000000)⟩, ⟨167, true, (4199/25000)⟩, ⟨367, true, (109541/1000000)⟩, ⟨345, true, (90923/500000)⟩, ⟨46, true, (1099/10000)⟩, ⟨589, true, (211/1600)⟩, ⟨149, true, (50931/500000)⟩, ⟨248, true, (114867/1000000)⟩, ⟨189, true, (7017/62500)⟩, ⟨139, true, (115253/1000000)⟩, ⟨129, true, (20963/200000)⟩, ⟨489, true, (5549/50000)⟩, ⟨126, true, (24901/250000)⟩, ⟨234, true, (117463/1000000)⟩, ⟨456, true, (348397/1000000)⟩, ⟨127, false, (251589/500000)⟩, ⟨259, true, (426279/1000000)⟩, ⟨128, true, (733449/1000000)⟩, ⟨249, true, (709413/1000000)⟩, ⟨278, true, (60399/250000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5463177659/11000000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨125, false, (413764206491/500000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (374897/500000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨49, false, (209435824087/250000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨12, false, (102835371791/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (324000163653/1375000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109840076979/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 31, 33, 34, 35, 36, 38, 39, 40, 41, 42, 44, 45, 46, 48, 49, 50, 51, 54, 57, 58, 59, 60, 66, 67, 69, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [46, 32, 85, 43, 44, 83, 28], ⟨346, true, (184421/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [47, 33, 86, 44, 89, 16, 5], ⟨368, true, (164281/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [57, 16, 2, 45, 49, 76, 38], ⟨569, true, (254583/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 0,2, true⟩, [58, 75, 53, 22, 74, 73], ⟨27, false, (444499/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,9, false⟩, [59, 76, 54, 23, 45, 58], ⟨279, false, (247947/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [60, 77, 55, 24, 54, 42, 47], ⟨479, true, (173229/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [1, 37, 90, 91, 65, 9, 43], ⟨146, false, (584543/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [2, 38, 91, 92, 65, 9], ⟨469, false, (609239/1000000)⟩⟩]
def state46 : List Endpoint := [⟨469, false, (609239/1000000)⟩, ⟨146, false, (584543/1000000)⟩, ⟨479, true, (173229/1000000)⟩, ⟨279, false, (247947/500000)⟩, ⟨27, false, (444499/1000000)⟩, ⟨569, true, (254583/1000000)⟩, ⟨368, true, (164281/1000000)⟩, ⟨346, true, (184421/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 1,8, false⟩, [3, 39, 92, 93, 63, 25, 47], ⟨168, false, (546673/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 7,8, false⟩, [4, 40, 93, 94, 27, 33], ⟨678, false, (43691/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [64, 23, 94, 10, 108, 32, 102], ⟨16, true, (1673/12500)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,1, true⟩, [65, 24, 95, 11, 59, 52], ⟨126, true, (99811/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [66, 36, 28, 62, 110, 34, 104], ⟨17, true, (4967/20000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [20, 86, 46, 93, 53, 87, 19], ⟨179, true, (12231/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,8, false⟩, [7, 46, 24, 43, 52, 62, 14], ⟨278, true, (15497/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 4,1, true⟩, [7, 46, 9, 25, 8, 52], ⟨147, false, (149293/500000)⟩⟩]
def state47 : List Endpoint := [⟨147, false, (149293/500000)⟩, ⟨278, true, (15497/62500)⟩, ⟨179, true, (12231/125000)⟩, ⟨17, true, (4967/20000)⟩, ⟨126, true, (99811/1000000)⟩, ⟨16, true, (1673/12500)⟩, ⟨678, false, (43691/200000)⟩, ⟨168, false, (546673/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(1,6,8), 7, 4,5, false⟩, [7, 21, 88, 48, 27, 61, 93], ⟨457, true, (149743/1000000)⟩⟩, ⟨.polynomial 55, [102, 27], ⟨124, true, (710801/1000000)⟩⟩, ⟨.polynomial 57, [103, 23], ⟨128, true, (92013/125000)⟩⟩, ⟨.polynomial 58, [104, 24], ⟨289, true, (92013/125000)⟩⟩, ⟨.polynomial 59, [117, 55, 21], ⟨24, true, (372133/1000000)⟩⟩, ⟨.polynomial 60, [118, 29, 108], ⟨25, true, (374869/1000000)⟩⟩, ⟨.polynomial 0, [119, 112, 22], ⟨28, true, (369383/1000000)⟩⟩, ⟨.polynomial 61, [117, 58, 22], ⟨34, true, (387321/1000000)⟩⟩]
def state48 : List Endpoint := [⟨34, true, (387321/1000000)⟩, ⟨28, true, (369383/1000000)⟩, ⟨25, true, (374869/1000000)⟩, ⟨24, true, (372133/1000000)⟩, ⟨289, true, (92013/125000)⟩, ⟨128, true, (92013/125000)⟩, ⟨124, true, (710801/1000000)⟩, ⟨457, true, (149743/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨34, true, (387321/1000000)⟩, ⟨28, true, (369383/1000000)⟩, ⟨25, true, (374869/1000000)⟩, ⟨24, true, (372133/1000000)⟩, ⟨289, true, (92013/125000)⟩, ⟨128, true, (92013/125000)⟩, ⟨124, true, (710801/1000000)⟩, ⟨457, true, (149743/1000000)⟩, ⟨147, false, (149293/500000)⟩, ⟨278, true, (15497/62500)⟩, ⟨179, true, (12231/125000)⟩, ⟨17, true, (4967/20000)⟩, ⟨126, true, (99811/1000000)⟩, ⟨16, true, (1673/12500)⟩, ⟨678, false, (43691/200000)⟩, ⟨168, false, (546673/1000000)⟩, ⟨146, false, (584543/1000000)⟩, ⟨479, true, (173229/1000000)⟩, ⟨279, false, (247947/500000)⟩, ⟨27, false, (444499/1000000)⟩, ⟨569, true, (254583/1000000)⟩, ⟨368, true, (164281/1000000)⟩, ⟨378, true, (88781/500000)⟩, ⟨678, true, (68127/500000)⟩, ⟨169, true, (6239/62500)⟩, ⟨478, true, (19751/200000)⟩, ⟨467, true, (110951/1000000)⟩, ⟨145, true, (73171/500000)⟩, ⟨29, true, (35297/250000)⟩, ⟨279, true, (353753/1000000)⟩, ⟨235, true, (331359/1000000)⟩, ⟨89, true, (515593/1000000)⟩, ⟨58, true, (45523/100000)⟩, ⟨578, true, (65993/500000)⟩, ⟨247, true, (24069/125000)⟩, ⟨156, true, (15917/62500)⟩, ⟨78, true, (37773/250000)⟩, ⟨167, true, (4199/25000)⟩, ⟨345, true, (90923/500000)⟩, ⟨248, true, (114867/1000000)⟩, ⟨189, true, (7017/62500)⟩, ⟨129, true, (20963/200000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5463177659/11000000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨125, false, (413764206491/500000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (374897/500000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨49, false, (209435824087/250000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨34, false, (40951167323/50000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨12, false, (102835371791/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (324000163653/1375000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109840076979/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 28, 29, 30, 33, 34, 35, 36, 40, 44, 45, 47, 49, 50, 51, 54, 56, 58, 62, 63, 65, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 62, [85, 13, 70], ⟨13, true, (1999/6250)⟩⟩, ⟨.polynomial 63, [86, 82, 22], ⟨38, true, (350281/1000000)⟩⟩, ⟨.polynomial 64, [13, 38, 65], ⟨18, true, (246221/500000)⟩⟩, ⟨.polynomial 88, [83, 15, 73], ⟨123, true, (285811/1000000)⟩⟩, ⟨.polynomial 66, [38, 81, 11], ⟨245, true, (87059/200000)⟩⟩, ⟨.polynomial 99, [39, 34, 22], ⟨249, true, (359767/500000)⟩⟩, ⟨.polynomial 67, [84, 18, 41], ⟨125, true, (447483/1000000)⟩⟩, ⟨.polynomial 68, [84, 16, 40], ⟨258, true, (236469/500000)⟩⟩]
def state49 : List Endpoint := [⟨258, true, (236469/500000)⟩, ⟨125, true, (447483/1000000)⟩, ⟨249, true, (359767/500000)⟩, ⟨245, true, (87059/200000)⟩, ⟨123, true, (285811/1000000)⟩, ⟨18, true, (246221/500000)⟩, ⟨38, true, (350281/1000000)⟩, ⟨13, true, (1999/6250)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 69, [86, 83, 28], ⟨259, true, (440583/1000000)⟩⟩, ⟨.polynomial 70, [21, 85, 46], ⟨127, true, (360771/1000000)⟩⟩, ⟨.polynomial 71, [56, 19, 73], ⟨127, false, (248411/500000)⟩⟩, ⟨.polynomial 71, [57, 1, 74], ⟨278, false, (384003/1000000)⟩⟩, ⟨.polynomial 73, [19, 38, 76], ⟨456, true, (176847/500000)⟩⟩, ⟨.polynomial 90, [50, 76, 36], ⟨168, true, (198607/500000)⟩⟩, ⟨.polynomial 2, [10, 53, 93, 20, 60], ⟨234, true, (29523/250000)⟩⟩, ⟨.polynomial 91, [21, 91, 49, 27, 4], ⟨246, true, (85869/500000)⟩⟩]
def state50 : List Endpoint := [⟨246, true, (85869/500000)⟩, ⟨234, true, (29523/250000)⟩, ⟨168, true, (198607/500000)⟩, ⟨456, true, (176847/500000)⟩, ⟨278, false, (384003/1000000)⟩, ⟨127, false, (248411/500000)⟩, ⟨127, true, (360771/1000000)⟩, ⟨259, true, (440583/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 74, [28, 25, 21, 92, 5], ⟨268, true, (46901/250000)⟩⟩, ⟨.polynomial 75, [22, 92, 58, 0, 62], ⟨126, true, (50299/500000)⟩⟩, ⟨.polynomial 5, [104, 91, 16, 56, 78], ⟨358, true, (6263/40000)⟩⟩, ⟨.polynomial 6, [25, 87, 58, 46, 70], ⟨148, true, (24033/200000)⟩⟩, ⟨.polynomial 7, [59, 87, 14, 88, 71], ⟨489, true, (56231/500000)⟩⟩, ⟨.polynomial 76, [110, 61, 104, 26, 73], ⟨129, true, (105227/1000000)⟩⟩, ⟨.polynomial 9, [21, 87, 105, 94, 76], ⟨139, true, (57829/500000)⟩⟩, ⟨.polynomial 10, [28, 88, 1, 89, 71], ⟨189, true, (7043/62500)⟩⟩]
def state51 : List Endpoint := [⟨189, true, (7043/62500)⟩, ⟨139, true, (57829/500000)⟩, ⟨129, true, (105227/1000000)⟩, ⟨489, true, (56231/500000)⟩, ⟨148, true, (24033/200000)⟩, ⟨358, true, (6263/40000)⟩, ⟨126, true, (50299/500000)⟩, ⟨268, true, (46901/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 100, [58, 87, 14, 49, 12], ⟨147, true, (139413/1000000)⟩⟩, ⟨.polynomial 100, [13, 33, 59, 88, 15], ⟨478, false, (134089/500000)⟩⟩, ⟨.polynomial 12, [24, 94, 58, 99, 70], ⟨48, true, (75417/500000)⟩⟩, ⟨.polynomial 13, [106, 7, 32, 100, 70], ⟨248, true, (11541/100000)⟩⟩, ⟨.polynomial 14, [22, 93, 6, 95, 75], ⟨149, true, (5159/50000)⟩⟩, ⟨.polynomial 15, [20, 8, 33, 96, 78], ⟨589, true, (67357/500000)⟩⟩, ⟨.polynomial 16, [60, 114, 101, 33, 107, 30, 87], ⟨237, true, (73511/500000)⟩⟩, ⟨.polynomial 19, [37, 112, 11, 119, 3, 44, 77], ⟨46, true, (110681/1000000)⟩⟩]
def state52 : List Endpoint := [⟨46, true, (110681/1000000)⟩, ⟨237, true, (73511/500000)⟩, ⟨589, true, (67357/500000)⟩, ⟨149, true, (5159/50000)⟩, ⟨248, true, (11541/100000)⟩, ⟨48, true, (75417/500000)⟩, ⟨478, false, (134089/500000)⟩, ⟨147, true, (139413/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 78, [112, 68, 108, 30, 1, 113, 93], ⟨367, true, (55569/500000)⟩⟩, ⟨.polynomial 21, [15, 69, 109, 30, 23, 114, 94], ⟨167, true, (174259/1000000)⟩⟩, ⟨.polynomial 22, [110, 65, 63, 115, 109, 70, 95], ⟨679, true, (43727/250000)⟩⟩, ⟨.polynomial 25, [45, 114, 104, 40, 12, 44, 80], ⟨137, true, (30319/250000)⟩⟩, ⟨.polynomial 80, [120, 40, 61, 64, 9, 65, 85], ⟨78, true, (7749/50000)⟩⟩, ⟨.polynomial 28, [123, 62, 18, 121, 35, 44, 90], ⟨347, true, (158517/1000000)⟩⟩, ⟨.polynomial 98, [30, 62, 8, 20, 29, 24, 83], ⟨156, true, (5383/20000)⟩⟩, ⟨.polynomial 30, [41, 102, 116, 36, 126, 105, 85], ⟨57, true, (174751/1000000)⟩⟩]
def state53 : List Endpoint := [⟨57, true, (174751/1000000)⟩, ⟨156, true, (5383/20000)⟩, ⟨347, true, (158517/1000000)⟩, ⟨78, true, (7749/50000)⟩, ⟨137, true, (30319/250000)⟩, ⟨679, true, (43727/250000)⟩, ⟨167, true, (174259/1000000)⟩, ⟨367, true, (55569/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨57, true, (174751/1000000)⟩, ⟨156, true, (5383/20000)⟩, ⟨347, true, (158517/1000000)⟩, ⟨78, true, (7749/50000)⟩, ⟨137, true, (30319/250000)⟩, ⟨679, true, (43727/250000)⟩, ⟨167, true, (174259/1000000)⟩, ⟨367, true, (55569/500000)⟩, ⟨46, true, (110681/1000000)⟩, ⟨237, true, (73511/500000)⟩, ⟨589, true, (67357/500000)⟩, ⟨149, true, (5159/50000)⟩, ⟨248, true, (11541/100000)⟩, ⟨48, true, (75417/500000)⟩, ⟨478, false, (134089/500000)⟩, ⟨147, true, (139413/1000000)⟩, ⟨189, true, (7043/62500)⟩, ⟨139, true, (57829/500000)⟩, ⟨129, true, (105227/1000000)⟩, ⟨489, true, (56231/500000)⟩, ⟨148, true, (24033/200000)⟩, ⟨358, true, (6263/40000)⟩, ⟨126, true, (50299/500000)⟩, ⟨268, true, (46901/250000)⟩, ⟨246, true, (85869/500000)⟩, ⟨234, true, (29523/250000)⟩, ⟨456, true, (176847/500000)⟩, ⟨127, false, (248411/500000)⟩, ⟨259, true, (440583/1000000)⟩, ⟨125, true, (447483/1000000)⟩, ⟨249, true, (359767/500000)⟩, ⟨245, true, (87059/200000)⟩, ⟨18, true, (246221/500000)⟩, ⟨38, true, (350281/1000000)⟩, ⟨28, true, (369383/1000000)⟩, ⟨128, true, (92013/125000)⟩, ⟨278, true, (15497/62500)⟩, ⟨179, true, (12231/125000)⟩, ⟨17, true, (4967/20000)⟩, ⟨678, false, (43691/200000)⟩, ⟨168, false, (546673/1000000)⟩, ⟨146, false, (584543/1000000)⟩, ⟨479, true, (173229/1000000)⟩, ⟨279, false, (247947/500000)⟩, ⟨27, false, (444499/1000000)⟩, ⟨378, true, (88781/500000)⟩, ⟨678, true, (68127/500000)⟩, ⟨478, true, (19751/200000)⟩, ⟨467, true, (110951/1000000)⟩, ⟨145, true, (73171/500000)⟩, ⟨279, true, (353753/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5463177659/11000000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨125, false, (413764206491/500000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (374897/500000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨49, false, (209435824087/250000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨12, false, (102835371791/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (324000163653/1375000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109840076979/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 31, 33, 34, 35, 37, 38, 41, 45, 49, 50, 51, 54, 55, 56, 57, 58, 59, 62, 63, 65, 66, 67, 69, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 95, [24, 71, 48, 35, 84, 20, 40], ⟨247, true, (39811/200000)⟩⟩, ⟨.polynomial 81, [32, 72, 50, 37, 30, 48, 60], ⟨578, true, (69201/500000)⟩⟩, ⟨.polynomial 33, [13, 38, 20, 49, 32, 73, 61], ⟨789, true, (117729/1000000)⟩⟩, ⟨.polynomial 82, [100, 0, 35, 53, 37, 40, 58], ⟨79, true, (132073/500000)⟩⟩, ⟨.polynomial 83, [97, 94, 11], ⟨37, true, (148569/500000)⟩⟩, ⟨.polynomial 37, [5, 8, 3], ⟨58, true, (468133/1000000)⟩⟩, ⟨.polynomial 38, [44, 9, 77], ⟨18, true, (49633/100000)⟩⟩, ⟨.polynomial 84, [10, 3, 4], ⟨89, true, (107371/200000)⟩⟩]
def state54 : List Endpoint := [⟨89, true, (107371/200000)⟩, ⟨18, true, (49633/100000)⟩, ⟨58, true, (468133/1000000)⟩, ⟨37, true, (148569/500000)⟩, ⟨79, true, (132073/500000)⟩, ⟨789, true, (117729/1000000)⟩, ⟨578, true, (69201/500000)⟩, ⟨247, true, (39811/200000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 39, [17, 93, 87], ⟨235, true, (166511/500000)⟩⟩, ⟨.polynomial 41, [8, 59, 51], ⟨249, true, (726037/1000000)⟩⟩, ⟨.polynomial 44, [32, 94, 16], ⟨127, true, (367857/1000000)⟩⟩, ⟨.polynomial 97, [0, 66, 82], ⟨278, false, (376917/1000000)⟩⟩, ⟨.polynomial 97, [1, 67, 48], ⟨178, false, (44393/200000)⟩⟩, ⟨.polynomial 45, [97, 96, 18], ⟨279, true, (90227/250000)⟩⟩, ⟨.polynomial 46, [18, 59, 85], ⟨138, true, (195919/500000)⟩⟩, ⟨.polynomial 47, [60, 92, 12], ⟨389, true, (388291/1000000)⟩⟩]
def state55 : List Endpoint := [⟨389, true, (388291/1000000)⟩, ⟨138, true, (195919/500000)⟩, ⟨279, true, (90227/250000)⟩, ⟨178, false, (44393/200000)⟩, ⟨278, false, (376917/1000000)⟩, ⟨127, true, (367857/1000000)⟩, ⟨249, true, (726037/1000000)⟩, ⟨235, true, (166511/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 49, [22, 87, 62], ⟨168, true, (403513/1000000)⟩⟩, ⟨.polynomial 50, [63, 22, 14], ⟨689, true, (428891/1000000)⟩⟩, ⟨.polynomial 52, [113, 61], ⟨29, true, (35939/250000)⟩⟩, ⟨.polynomial 101, [58, 33], ⟨468, false, (29607/100000)⟩⟩, ⟨.polynomial 87, [46, 61], ⟨145, true, (18949/125000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [65, 105, 111, 117, 54, 108, 66], ⟨368, true, (164521/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [66, 106, 112, 118, 35, 34, 69], ⟨468, true, (22627/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [92, 46, 112, 119, 115, 22, 70], ⟨467, true, (28041/250000)⟩⟩]
def state56 : List Endpoint := [⟨467, true, (28041/250000)⟩, ⟨468, true, (22627/200000)⟩, ⟨368, true, (164521/1000000)⟩, ⟨145, true, (18949/125000)⟩, ⟨468, false, (29607/100000)⟩, ⟨29, true, (35939/250000)⟩, ⟨689, true, (428891/1000000)⟩, ⟨168, true, (403513/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [92, 103, 24, 19, 37, 105, 100], ⟨478, true, (62/625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [92, 3, 114, 118, 119, 19], ⟨56, true, (190989/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [93, 4, 115, 119, 94, 47], ⟨356, false, (556573/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [94, 5, 116, 120, 118, 44, 43], ⟨169, true, (99959/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [93, 43, 66, 120, 117, 5, 11], ⟨678, true, (138183/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [93, 71, 25, 121, 62, 110, 13], ⟨378, true, (178981/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,1, true⟩, [88, 72, 16, 29, 89, 41], ⟨147, false, (912/3125)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [89, 73, 17, 30, 89], ⟨479, false, (316009/1000000)⟩⟩]
def state57 : List Endpoint := [⟨479, false, (316009/1000000)⟩, ⟨147, false, (912/3125)⟩, ⟨378, true, (178981/1000000)⟩, ⟨678, true, (138183/1000000)⟩, ⟨169, true, (99959/1000000)⟩, ⟨356, false, (556573/1000000)⟩, ⟨56, true, (190989/1000000)⟩, ⟨478, true, (62/625)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨479, false, (316009/1000000)⟩, ⟨147, false, (912/3125)⟩, ⟨378, true, (178981/1000000)⟩, ⟨678, true, (138183/1000000)⟩, ⟨169, true, (99959/1000000)⟩, ⟨356, false, (556573/1000000)⟩, ⟨56, true, (190989/1000000)⟩, ⟨478, true, (62/625)⟩, ⟨467, true, (28041/250000)⟩, ⟨468, true, (22627/200000)⟩, ⟨145, true, (18949/125000)⟩, ⟨468, false, (29607/100000)⟩, ⟨29, true, (35939/250000)⟩, ⟨689, true, (428891/1000000)⟩, ⟨168, true, (403513/1000000)⟩, ⟨138, true, (195919/500000)⟩, ⟨279, true, (90227/250000)⟩, ⟨178, false, (44393/200000)⟩, ⟨278, false, (376917/1000000)⟩, ⟨127, true, (367857/1000000)⟩, ⟨249, true, (726037/1000000)⟩, ⟨235, true, (166511/500000)⟩, ⟨89, true, (107371/200000)⟩, ⟨18, true, (49633/100000)⟩, ⟨58, true, (468133/1000000)⟩, ⟨789, true, (117729/1000000)⟩, ⟨578, true, (69201/500000)⟩, ⟨247, true, (39811/200000)⟩, ⟨156, true, (5383/20000)⟩, ⟨347, true, (158517/1000000)⟩, ⟨78, true, (7749/50000)⟩, ⟨679, true, (43727/250000)⟩, ⟨167, true, (174259/1000000)⟩, ⟨367, true, (55569/500000)⟩, ⟨46, true, (110681/1000000)⟩, ⟨589, true, (67357/500000)⟩, ⟨149, true, (5159/50000)⟩, ⟨248, true, (11541/100000)⟩, ⟨147, true, (139413/1000000)⟩, ⟨189, true, (7043/62500)⟩, ⟨139, true, (57829/500000)⟩, ⟨129, true, (105227/1000000)⟩, ⟨489, true, (56231/500000)⟩, ⟨126, true, (50299/500000)⟩, ⟨234, true, (29523/250000)⟩, ⟨456, true, (176847/500000)⟩, ⟨127, false, (248411/500000)⟩, ⟨259, true, (440583/1000000)⟩, ⟨128, true, (92013/125000)⟩, ⟨278, true, (15497/62500)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5463177659/11000000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨125, false, (413764206491/500000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (374897/500000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨49, false, (209435824087/250000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨12, false, (102835371791/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (324000163653/1375000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109840076979/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 31, 33, 34, 35, 37, 38, 39, 40, 42, 43, 44, 47, 48, 49, 50, 51, 54, 57, 58, 59, 60, 67, 68, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 2,8, false⟩, [46, 32, 83, 43, 48, 49], ⟨268, true, (187997/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [47, 33, 84, 44, 45, 82, 30], ⟨346, true, (37283/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [48, 34, 85, 45, 88, 17, 4], ⟨368, true, (166349/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [57, 17, 2, 46, 50, 75, 38], ⟨569, true, (132711/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 0,2, true⟩, [58, 74, 53, 23, 73, 72], ⟨27, false, (27719/62500)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,9, false⟩, [59, 75, 54, 24, 46, 58], ⟨279, false, (488331/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [60, 76, 55, 25, 26, 42, 48], ⟨479, true, (88199/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [1, 38, 89, 90, 34, 27], ⟨246, true, (88089/500000)⟩⟩]
def state58 : List Endpoint := [⟨246, true, (88089/500000)⟩, ⟨479, true, (88199/500000)⟩, ⟨279, false, (488331/1000000)⟩, ⟨27, false, (27719/62500)⟩, ⟨569, true, (132711/500000)⟩, ⟨368, true, (166349/1000000)⟩, ⟨346, true, (37283/200000)⟩, ⟨268, true, (187997/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [2, 39, 90, 91, 66, 9, 44], ⟨146, false, (577013/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [3, 40, 91, 92, 66, 9], ⟨469, false, (301253/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 1,8, false⟩, [4, 41, 92, 93, 64, 27, 49], ⟨168, false, (269743/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 7,8, false⟩, [5, 42, 93, 94, 29, 36], ⟨678, false, (210933/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [65, 25, 94, 11, 108, 35, 102], ⟨16, true, (6791/50000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,1, true⟩, [66, 26, 95, 12, 61, 54], ⟨126, true, (100733/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [67, 39, 30, 63, 110, 37, 104], ⟨17, true, (10367/40000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [20, 86, 48, 93, 55, 87, 19], ⟨179, true, (24487/250000)⟩⟩]
def state59 : List Endpoint := [⟨179, true, (24487/250000)⟩, ⟨17, true, (10367/40000)⟩, ⟨126, true, (100733/1000000)⟩, ⟨16, true, (6791/50000)⟩, ⟨678, false, (210933/1000000)⟩, ⟨168, false, (269743/500000)⟩, ⟨469, false, (301253/500000)⟩, ⟨146, false, (577013/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,8, false⟩, [7, 48, 24, 54, 53, 64, 15], ⟨278, true, (126801/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 4,1, true⟩, [7, 48, 10, 25, 8, 53], ⟨147, false, (884/3125)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 4,5, false⟩, [7, 21, 88, 50, 28, 63, 93], ⟨457, true, (152947/1000000)⟩⟩, ⟨.polynomial 55, [102, 27], ⟨124, true, (356007/500000)⟩⟩, ⟨.polynomial 57, [103, 23], ⟨128, true, (738033/1000000)⟩⟩, ⟨.polynomial 58, [104, 24], ⟨289, true, (738033/1000000)⟩⟩, ⟨.polynomial 59, [117, 56, 14], ⟨24, true, (379859/1000000)⟩⟩, ⟨.polynomial 60, [118, 29, 108], ⟨25, true, (376989/1000000)⟩⟩]
def state60 : List Endpoint := [⟨25, true, (376989/1000000)⟩, ⟨24, true, (379859/1000000)⟩, ⟨289, true, (738033/1000000)⟩, ⟨128, true, (738033/1000000)⟩, ⟨124, true, (356007/500000)⟩, ⟨457, true, (152947/1000000)⟩, ⟨147, false, (884/3125)⟩, ⟨278, true, (126801/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 0, [119, 112, 23], ⟨28, true, (373997/1000000)⟩⟩, ⟨.polynomial 61, [117, 59, 23], ⟨34, true, (24381/62500)⟩⟩, ⟨.polynomial 62, [118, 13, 103], ⟨13, true, (16091/50000)⟩⟩, ⟨.polynomial 63, [119, 115, 24], ⟨38, true, (352349/1000000)⟩⟩, ⟨.polynomial 64, [13, 58, 98], ⟨18, true, (101431/200000)⟩⟩, ⟨.polynomial 88, [116, 15, 106], ⟨123, true, (286733/1000000)⟩⟩, ⟨.polynomial 66, [57, 114, 11], ⟨245, true, (222501/500000)⟩⟩, ⟨.polynomial 99, [58, 47, 24], ⟨249, true, (736361/1000000)⟩⟩]
def state61 : List Endpoint := [⟨249, true, (736361/1000000)⟩, ⟨245, true, (222501/500000)⟩, ⟨123, true, (286733/1000000)⟩, ⟨18, true, (101431/200000)⟩, ⟨38, true, (352349/1000000)⟩, ⟨13, true, (16091/50000)⟩, ⟨34, true, (24381/62500)⟩, ⟨28, true, (373997/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨249, true, (736361/1000000)⟩, ⟨245, true, (222501/500000)⟩, ⟨123, true, (286733/1000000)⟩, ⟨18, true, (101431/200000)⟩, ⟨38, true, (352349/1000000)⟩, ⟨13, true, (16091/50000)⟩, ⟨34, true, (24381/62500)⟩, ⟨28, true, (373997/1000000)⟩, ⟨25, true, (376989/1000000)⟩, ⟨24, true, (379859/1000000)⟩, ⟨289, true, (738033/1000000)⟩, ⟨128, true, (738033/1000000)⟩, ⟨124, true, (356007/500000)⟩, ⟨457, true, (152947/1000000)⟩, ⟨147, false, (884/3125)⟩, ⟨278, true, (126801/500000)⟩, ⟨179, true, (24487/250000)⟩, ⟨17, true, (10367/40000)⟩, ⟨126, true, (100733/1000000)⟩, ⟨678, false, (210933/1000000)⟩, ⟨168, false, (269743/500000)⟩, ⟨146, false, (577013/1000000)⟩, ⟨479, true, (88199/500000)⟩, ⟨279, false, (488331/1000000)⟩, ⟨27, false, (27719/62500)⟩, ⟨569, true, (132711/500000)⟩, ⟨368, true, (166349/1000000)⟩, ⟨378, true, (178981/1000000)⟩, ⟨678, true, (138183/1000000)⟩, ⟨169, true, (99959/1000000)⟩, ⟨478, true, (62/625)⟩, ⟨467, true, (28041/250000)⟩, ⟨468, true, (22627/200000)⟩, ⟨145, true, (18949/125000)⟩, ⟨468, false, (29607/100000)⟩, ⟨29, true, (35939/250000)⟩, ⟨279, true, (90227/250000)⟩, ⟨235, true, (166511/500000)⟩, ⟨89, true, (107371/200000)⟩, ⟨58, true, (468133/1000000)⟩, ⟨578, true, (69201/500000)⟩, ⟨247, true, (39811/200000)⟩, ⟨156, true, (5383/20000)⟩, ⟨78, true, (7749/50000)⟩, ⟨167, true, (174259/1000000)⟩, ⟨248, true, (11541/100000)⟩, ⟨147, true, (139413/1000000)⟩, ⟨189, true, (7043/62500)⟩, ⟨129, true, (105227/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5463177659/11000000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨125, false, (413764206491/500000000000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (374897/500000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨49, false, (209435824087/250000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨12, false, (102835371791/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (324000163653/1375000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109840076979/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 25, 26, 27, 28, 29, 34, 35, 36, 39, 40, 41, 42, 43, 44, 48, 53, 54, 56, 58, 59, 60, 62, 64, 69, 70, 71, 73, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 67, [84, 18, 42], ⟨125, true, (462883/1000000)⟩⟩, ⟨.polynomial 69, [85, 82, 26], ⟨259, true, (225711/500000)⟩⟩, ⟨.polynomial 70, [20, 84, 46], ⟨127, true, (45999/125000)⟩⟩, ⟨.polynomial 71, [56, 18, 72], ⟨127, false, (122793/250000)⟩⟩, ⟨.polynomial 71, [57, 1, 73], ⟨278, false, (188391/500000)⟩⟩, ⟨.polynomial 73, [18, 36, 75], ⟨456, true, (358111/1000000)⟩⟩, ⟨.polynomial 102, [52, 37, 50], ⟨146, true, (106459/250000)⟩⟩, ⟨.polynomial 89, [77, 47, 35], ⟨568, true, (73917/200000)⟩⟩]
def state62 : List Endpoint := [⟨568, true, (73917/200000)⟩, ⟨146, true, (106459/250000)⟩, ⟨456, true, (358111/1000000)⟩, ⟨278, false, (188391/500000)⟩, ⟨127, false, (122793/250000)⟩, ⟨127, true, (45999/125000)⟩, ⟨259, true, (225711/500000)⟩, ⟨125, true, (462883/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 2, [10, 53, 93, 20, 61], ⟨234, true, (118539/1000000)⟩⟩, ⟨.polynomial 103, [50, 90, 9, 91, 32], ⟨246, true, (5567/31250)⟩⟩, ⟨.polynomial 74, [28, 25, 21, 92, 6], ⟨268, true, (191751/1000000)⟩⟩, ⟨.polynomial 75, [22, 92, 59, 0, 63], ⟨126, true, (101389/1000000)⟩⟩, ⟨.polynomial 6, [24, 86, 57, 45, 70], ⟨148, true, (60661/500000)⟩⟩, ⟨.polynomial 7, [58, 86, 13, 87, 71], ⟨489, true, (114803/1000000)⟩⟩, ⟨.polynomial 76, [109, 61, 103, 25, 73], ⟨129, true, (52759/500000)⟩⟩, ⟨.polynomial 9, [20, 86, 104, 93, 76], ⟨139, true, (115941/1000000)⟩⟩]
def state63 : List Endpoint := [⟨139, true, (115941/1000000)⟩, ⟨129, true, (52759/500000)⟩, ⟨489, true, (114803/1000000)⟩, ⟨148, true, (60661/500000)⟩, ⟨126, true, (101389/1000000)⟩, ⟨268, true, (191751/1000000)⟩, ⟨246, true, (5567/31250)⟩, ⟨234, true, (118539/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 10, [27, 87, 1, 88, 71], ⟨189, true, (28247/250000)⟩⟩, ⟨.polynomial 100, [58, 86, 14, 47, 12], ⟨147, true, (146017/1000000)⟩⟩, ⟨.polynomial 100, [13, 32, 59, 87, 15], ⟨478, false, (59833/250000)⟩⟩, ⟨.polynomial 12, [23, 93, 58, 98, 70], ⟨48, true, (76819/500000)⟩⟩, ⟨.polynomial 13, [105, 7, 31, 99, 70], ⟨248, true, (57913/500000)⟩⟩, ⟨.polynomial 104, [100, 13, 47, 95, 55], ⟨358, true, (21043/125000)⟩⟩, ⟨.polynomial 14, [22, 93, 7, 95, 76], ⟨149, true, (52661/500000)⟩⟩, ⟨.polynomial 15, [21, 9, 33, 96, 79], ⟨589, true, (137517/1000000)⟩⟩]
def state64 : List Endpoint := [⟨589, true, (137517/1000000)⟩, ⟨149, true, (52661/500000)⟩, ⟨358, true, (21043/125000)⟩, ⟨248, true, (57913/500000)⟩, ⟨48, true, (76819/500000)⟩, ⟨478, false, (59833/250000)⟩, ⟨147, true, (146017/1000000)⟩, ⟨189, true, (28247/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 16, [61, 114, 101, 33, 107, 30, 88], ⟨237, true, (74331/500000)⟩⟩, ⟨.polynomial 78, [111, 68, 107, 29, 0, 112, 92], ⟨367, true, (2811/25000)⟩⟩, ⟨.polynomial 21, [14, 69, 108, 29, 23, 113, 93], ⟨167, true, (35793/200000)⟩⟩, ⟨.polynomial 22, [109, 65, 63, 114, 108, 70, 94], ⟨679, true, (36089/200000)⟩⟩, ⟨.polynomial 105, [104, 64, 57, 3, 12, 110, 24], ⟨369, true, (60271/500000)⟩⟩, ⟨.polynomial 25, [45, 114, 104, 40, 13, 44, 81], ⟨137, true, (1529/12500)⟩⟩, ⟨.polynomial 106, [62, 65, 117, 30, 10, 111, 82], ⟨46, true, (22611/200000)⟩⟩, ⟨.polynomial 80, [121, 41, 61, 66, 11, 67, 87], ⟨78, true, (31587/200000)⟩⟩]
def state65 : List Endpoint := [⟨78, true, (31587/200000)⟩, ⟨46, true, (22611/200000)⟩, ⟨137, true, (1529/12500)⟩, ⟨369, true, (60271/500000)⟩, ⟨679, true, (36089/200000)⟩, ⟨167, true, (35793/200000)⟩, ⟨367, true, (2811/25000)⟩, ⟨237, true, (74331/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 28, [124, 62, 10, 122, 36, 45, 92], ⟨347, true, (161841/1000000)⟩⟩, ⟨.polynomial 107, [34, 62, 106, 21, 31, 26, 89], ⟨156, true, (280993/1000000)⟩⟩, ⟨.polynomial 30, [42, 103, 117, 37, 127, 106, 87], ⟨57, true, (8831/50000)⟩⟩, ⟨.polynomial 95, [25, 104, 66, 46, 117, 22, 55], ⟨247, true, (205067/1000000)⟩⟩, ⟨.polynomial 81, [37, 105, 69, 51, 35, 66, 93], ⟨578, true, (3597/25000)⟩⟩, ⟨.polynomial 33, [14, 52, 22, 67, 37, 106, 94], ⟨789, true, (24179/200000)⟩⟩, ⟨.polynomial 82, [133, 0, 41, 74, 45, 54, 91], ⟨79, true, (441/1600)⟩⟩, ⟨.polynomial 83, [130, 127, 13], ⟨37, true, (7461/25000)⟩⟩]
def state66 : List Endpoint := [⟨37, true, (7461/25000)⟩, ⟨79, true, (441/1600)⟩, ⟨789, true, (24179/200000)⟩, ⟨578, true, (3597/25000)⟩, ⟨247, true, (205067/1000000)⟩, ⟨57, true, (8831/50000)⟩, ⟨156, true, (280993/1000000)⟩, ⟨347, true, (161841/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨37, true, (7461/25000)⟩, ⟨79, true, (441/1600)⟩, ⟨789, true, (24179/200000)⟩, ⟨578, true, (3597/25000)⟩, ⟨247, true, (205067/1000000)⟩, ⟨57, true, (8831/50000)⟩, ⟨156, true, (280993/1000000)⟩, ⟨347, true, (161841/1000000)⟩, ⟨78, true, (31587/200000)⟩, ⟨46, true, (22611/200000)⟩, ⟨137, true, (1529/12500)⟩, ⟨369, true, (60271/500000)⟩, ⟨679, true, (36089/200000)⟩, ⟨167, true, (35793/200000)⟩, ⟨367, true, (2811/25000)⟩, ⟨237, true, (74331/500000)⟩, ⟨589, true, (137517/1000000)⟩, ⟨149, true, (52661/500000)⟩, ⟨358, true, (21043/125000)⟩, ⟨248, true, (57913/500000)⟩, ⟨48, true, (76819/500000)⟩, ⟨478, false, (59833/250000)⟩, ⟨147, true, (146017/1000000)⟩, ⟨189, true, (28247/250000)⟩, ⟨139, true, (115941/1000000)⟩, ⟨129, true, (52759/500000)⟩, ⟨489, true, (114803/1000000)⟩, ⟨126, true, (101389/1000000)⟩, ⟨268, true, (191751/1000000)⟩, ⟨234, true, (118539/1000000)⟩, ⟨456, true, (358111/1000000)⟩, ⟨127, false, (122793/250000)⟩, ⟨259, true, (225711/500000)⟩, ⟨38, true, (352349/1000000)⟩, ⟨128, true, (738033/1000000)⟩, ⟨278, true, (126801/500000)⟩, ⟨179, true, (24487/250000)⟩, ⟨17, true, (10367/40000)⟩, ⟨678, false, (210933/1000000)⟩, ⟨146, false, (577013/1000000)⟩, ⟨479, true, (88199/500000)⟩, ⟨279, false, (488331/1000000)⟩, ⟨27, false, (27719/62500)⟩, ⟨368, true, (166349/1000000)⟩, ⟨378, true, (178981/1000000)⟩, ⟨678, true, (138183/1000000)⟩, ⟨478, true, (62/625)⟩, ⟨279, true, (90227/250000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5463177659/11000000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (374897/500000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨49, false, (209435824087/250000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨12, false, (102835371791/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (324000163653/1375000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109840076979/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 31, 34, 36, 38, 44, 51, 55, 56, 57, 59, 61, 62, 63, 64, 66, 67, 68, 70, 76, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 37, [5, 8, 3], ⟨58, true, (95687/200000)⟩⟩, ⟨.polynomial 38, [38, 9, 68], ⟨18, true, (51011/100000)⟩⟩, ⟨.polynomial 84, [10, 3, 4], ⟨89, true, (110891/200000)⟩⟩, ⟨.polynomial 39, [18, 84, 78], ⟨235, true, (167331/500000)⟩⟩, ⟨.polynomial 108, [88, 83, 15], ⟨239, true, (153271/500000)⟩⟩, ⟨.polynomial 41, [9, 52, 45], ⟨249, true, (742373/1000000)⟩⟩, ⟨.polynomial 44, [33, 86, 19], ⟨127, true, (186677/500000)⟩⟩, ⟨.polynomial 97, [0, 59, 74], ⟨278, false, (18571/50000)⟩⟩]
def state67 : List Endpoint := [⟨278, false, (18571/50000)⟩, ⟨127, true, (186677/500000)⟩, ⟨249, true, (742373/1000000)⟩, ⟨239, true, (153271/500000)⟩, ⟨235, true, (167331/500000)⟩, ⟨89, true, (110891/200000)⟩, ⟨18, true, (51011/100000)⟩, ⟨58, true, (95687/200000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 97, [1, 60, 43], ⟨178, false, (105409/500000)⟩⟩, ⟨.polynomial 45, [89, 88, 21], ⟨279, true, (73289/200000)⟩⟩, ⟨.polynomial 46, [20, 54, 77], ⟨138, true, (394301/1000000)⟩⟩, ⟨.polynomial 47, [55, 84, 13], ⟨389, true, (98219/250000)⟩⟩, ⟨.polynomial 49, [25, 79, 57], ⟨168, true, (102537/250000)⟩⟩, ⟨.polynomial 50, [58, 25, 15], ⟨689, true, (439523/1000000)⟩⟩, ⟨.polynomial 52, [105, 55], ⟨29, true, (72909/500000)⟩⟩, ⟨.polynomial 101, [53, 36], ⟨468, false, (34419/125000)⟩⟩]
def state68 : List Endpoint := [⟨468, false, (34419/125000)⟩, ⟨29, true, (72909/500000)⟩, ⟨689, true, (439523/1000000)⟩, ⟨168, true, (102537/250000)⟩, ⟨389, true, (98219/250000)⟩, ⟨138, true, (394301/1000000)⟩, ⟨279, true, (73289/200000)⟩, ⟨178, false, (105409/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 87, [46, 55], ⟨145, true, (78061/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [59, 97, 103, 109, 37, 36, 63], ⟨468, true, (114101/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [83, 46, 103, 110, 106, 22, 64], ⟨467, true, (113271/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [83, 94, 24, 19, 39, 96, 91], ⟨478, true, (99501/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [83, 63, 105, 109, 110, 19], ⟨56, true, (96341/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [84, 64, 106, 110, 85, 39], ⟨356, false, (277319/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [85, 65, 107, 111, 109, 46, 45], ⟨169, true, (20011/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [84, 45, 60, 111, 108, 5, 10], ⟨678, true, (13963/100000)⟩⟩]
def state69 : List Endpoint := [⟨678, true, (13963/100000)⟩, ⟨169, true, (20011/200000)⟩, ⟨356, false, (277319/500000)⟩, ⟨56, true, (96341/500000)⟩, ⟨478, true, (99501/1000000)⟩, ⟨467, true, (113271/1000000)⟩, ⟨468, true, (114101/1000000)⟩, ⟨145, true, (78061/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [84, 64, 25, 112, 57, 101, 12], ⟨378, true, (180899/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,1, true⟩, [79, 65, 15, 29, 80, 42], ⟨147, false, (69777/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [80, 66, 16, 30, 80], ⟨479, false, (15223/50000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,8, false⟩, [58, 40, 107, 54, 61, 62], ⟨268, true, (19209/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [59, 41, 108, 55, 57, 106, 35], ⟨346, true, (94111/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [60, 42, 109, 56, 112, 18, 4], ⟨368, true, (168193/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [82, 17, 2, 57, 62, 99, 46], ⟨569, true, (273859/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 0,2, true⟩, [83, 98, 66, 24, 97, 96], ⟨27, false, (442619/1000000)⟩⟩]
def state70 : List Endpoint := [⟨27, false, (442619/1000000)⟩, ⟨569, true, (273859/1000000)⟩, ⟨368, true, (168193/1000000)⟩, ⟨346, true, (94111/500000)⟩, ⟨268, true, (19209/100000)⟩, ⟨479, false, (15223/50000)⟩, ⟨147, false, (69777/250000)⟩, ⟨378, true, (180899/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨27, false, (442619/1000000)⟩, ⟨569, true, (273859/1000000)⟩, ⟨368, true, (168193/1000000)⟩, ⟨346, true, (94111/500000)⟩, ⟨268, true, (19209/100000)⟩, ⟨479, false, (15223/50000)⟩, ⟨147, false, (69777/250000)⟩, ⟨378, true, (180899/1000000)⟩, ⟨678, true, (13963/100000)⟩, ⟨169, true, (20011/200000)⟩, ⟨356, false, (277319/500000)⟩, ⟨56, true, (96341/500000)⟩, ⟨478, true, (99501/1000000)⟩, ⟨467, true, (113271/1000000)⟩, ⟨468, true, (114101/1000000)⟩, ⟨145, true, (78061/500000)⟩, ⟨468, false, (34419/125000)⟩, ⟨29, true, (72909/500000)⟩, ⟨689, true, (439523/1000000)⟩, ⟨279, true, (73289/200000)⟩, ⟨178, false, (105409/500000)⟩, ⟨278, false, (18571/50000)⟩, ⟨127, true, (186677/500000)⟩, ⟨249, true, (742373/1000000)⟩, ⟨239, true, (153271/500000)⟩, ⟨235, true, (167331/500000)⟩, ⟨89, true, (110891/200000)⟩, ⟨18, true, (51011/100000)⟩, ⟨58, true, (95687/200000)⟩, ⟨789, true, (24179/200000)⟩, ⟨578, true, (3597/25000)⟩, ⟨247, true, (205067/1000000)⟩, ⟨156, true, (280993/1000000)⟩, ⟨78, true, (31587/200000)⟩, ⟨46, true, (22611/200000)⟩, ⟨679, true, (36089/200000)⟩, ⟨167, true, (35793/200000)⟩, ⟨367, true, (2811/25000)⟩, ⟨149, true, (52661/500000)⟩, ⟨248, true, (57913/500000)⟩, ⟨147, true, (146017/1000000)⟩, ⟨189, true, (28247/250000)⟩, ⟨139, true, (115941/1000000)⟩, ⟨129, true, (52759/500000)⟩, ⟨489, true, (114803/1000000)⟩, ⟨456, true, (358111/1000000)⟩, ⟨127, false, (122793/250000)⟩, ⟨128, true, (738033/1000000)⟩, ⟨278, true, (126801/500000)⟩, ⟨179, true, (24487/250000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5463177659/11000000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (374897/500000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨12, false, (102835371791/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (324000163653/1375000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 38, 40, 41, 44, 45, 46, 49, 51, 54, 55, 56, 57, 58, 62, 63, 66, 67, 68, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,8,1), 7, 2,9, false⟩, [54, 68, 48, 22, 43, 53], ⟨279, false, (240813/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [55, 69, 49, 23, 24, 39, 45], ⟨479, true, (36053/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [1, 37, 81, 82, 33, 25], ⟨246, true, (91473/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [2, 38, 82, 83, 60, 9, 41], ⟨146, false, (570007/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [3, 39, 83, 84, 60, 9], ⟨469, false, (596469/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 1,7, false⟩, [4, 40, 84, 85, 51, 54], ⟨167, false, (282573/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 1,8, false⟩, [5, 41, 85, 86, 60, 26, 47], ⟨168, false, (533123/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 7,8, false⟩, [6, 42, 86, 87, 28, 36], ⟨678, false, (204637/1000000)⟩⟩]
def state71 : List Endpoint := [⟨678, false, (204637/1000000)⟩, ⟨168, false, (533123/1000000)⟩, ⟨167, false, (282573/1000000)⟩, ⟨469, false, (596469/1000000)⟩, ⟨146, false, (570007/1000000)⟩, ⟨246, true, (91473/500000)⟩, ⟨479, true, (36053/200000)⟩, ⟨279, false, (240813/500000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [61, 26, 87, 12, 101, 35, 95], ⟨16, true, (137283/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,1, true⟩, [62, 27, 88, 13, 56, 52], ⟨126, true, (50747/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [63, 39, 29, 58, 103, 37, 97], ⟨17, true, (267489/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [21, 80, 48, 87, 53, 81, 20], ⟨179, true, (98029/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,8, false⟩, [8, 48, 25, 52, 51, 59, 16], ⟨278, true, (129503/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 4,1, true⟩, [8, 48, 11, 26, 9, 51], ⟨147, false, (269321/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 4,5, false⟩, [7, 22, 82, 50, 29, 59, 87], ⟨457, true, (155779/1000000)⟩⟩, ⟨.polynomial 57, [95, 23], ⟨128, true, (18487/25000)⟩⟩]
def state72 : List Endpoint := [⟨128, true, (18487/25000)⟩, ⟨457, true, (155779/1000000)⟩, ⟨147, false, (269321/1000000)⟩, ⟨278, true, (129503/500000)⟩, ⟨179, true, (98029/1000000)⟩, ⟨17, true, (267489/1000000)⟩, ⟨126, true, (50747/500000)⟩, ⟨16, true, (137283/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 59, [108, 50, 13], ⟨24, true, (389001/1000000)⟩⟩, ⟨.polynomial 60, [109, 28, 99], ⟨25, true, (189341/500000)⟩⟩, ⟨.polynomial 0, [110, 103, 22], ⟨28, true, (37809/100000)⟩⟩, ⟨.polynomial 61, [108, 53, 22], ⟨34, true, (394277/1000000)⟩⟩, ⟨.polynomial 62, [109, 11, 95], ⟨13, true, (323283/1000000)⟩⟩, ⟨.polynomial 63, [110, 106, 23], ⟨38, true, (354193/1000000)⟩⟩, ⟨.polynomial 64, [11, 55, 90], ⟨18, true, (64803/125000)⟩⟩, ⟨.polynomial 66, [54, 104, 8], ⟨245, true, (226923/500000)⟩⟩]
def state73 : List Endpoint := [⟨245, true, (226923/500000)⟩, ⟨18, true, (64803/125000)⟩, ⟨38, true, (354193/1000000)⟩, ⟨13, true, (323283/1000000)⟩, ⟨34, true, (394277/1000000)⟩, ⟨28, true, (37809/100000)⟩, ⟨25, true, (189341/500000)⟩, ⟨24, true, (389001/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 109, [55, 46, 64], ⟨124, true, (362219/500000)⟩⟩, ⟨.polynomial 99, [56, 44, 23], ⟨249, true, (751777/1000000)⟩⟩, ⟨.polynomial 67, [108, 16, 58], ⟨125, true, (475487/1000000)⟩⟩, ⟨.polynomial 69, [109, 106, 28], ⟨259, true, (459859/1000000)⟩⟩, ⟨.polynomial 70, [18, 108, 64], ⟨127, true, (373459/1000000)⟩⟩, ⟨.polynomial 71, [83, 16, 97], ⟨127, false, (60721/125000)⟩⟩, ⟨.polynomial 71, [84, 1, 98], ⟨278, false, (74263/200000)⟩⟩, ⟨.polynomial 110, [18, 50, 60], ⟨289, true, (373173/500000)⟩⟩]
def state74 : List Endpoint := [⟨289, true, (373173/500000)⟩, ⟨278, false, (74263/200000)⟩, ⟨127, false, (60721/125000)⟩, ⟨127, true, (373459/1000000)⟩, ⟨259, true, (459859/1000000)⟩, ⟨125, true, (475487/1000000)⟩, ⟨249, true, (751777/1000000)⟩, ⟨124, true, (362219/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 73, [17, 45, 101], ⟨456, true, (7241/20000)⟩⟩, ⟨.polynomial 102, [73, 46, 69], ⟨146, true, (438253/1000000)⟩⟩, ⟨.polynomial 89, [103, 64, 42], ⟨568, true, (37651/100000)⟩⟩, ⟨.polynomial 111, [14, 120, 124, 12, 99], ⟨16, true, (138329/1000000)⟩⟩, ⟨.polynomial 112, [119, 10, 60, 75, 89], ⟨234, true, (120347/1000000)⟩⟩, ⟨.polynomial 74, [27, 24, 21, 117, 7], ⟨268, true, (24461/125000)⟩⟩, ⟨.polynomial 75, [22, 117, 81, 0, 91], ⟨126, true, (102081/1000000)⟩⟩, ⟨.polynomial 6, [14, 112, 78, 54, 97], ⟨148, true, (15481/125000)⟩⟩]
def state75 : List Endpoint := [⟨148, true, (15481/125000)⟩, ⟨126, true, (102081/1000000)⟩, ⟨268, true, (24461/125000)⟩, ⟨234, true, (120347/1000000)⟩, ⟨16, true, (138329/1000000)⟩, ⟨568, true, (37651/100000)⟩, ⟨146, true, (438253/1000000)⟩, ⟨456, true, (7241/20000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨148, true, (15481/125000)⟩, ⟨126, true, (102081/1000000)⟩, ⟨268, true, (24461/125000)⟩, ⟨234, true, (120347/1000000)⟩, ⟨16, true, (138329/1000000)⟩, ⟨568, true, (37651/100000)⟩, ⟨146, true, (438253/1000000)⟩, ⟨456, true, (7241/20000)⟩, ⟨289, true, (373173/500000)⟩, ⟨278, false, (74263/200000)⟩, ⟨127, false, (60721/125000)⟩, ⟨127, true, (373459/1000000)⟩, ⟨259, true, (459859/1000000)⟩, ⟨125, true, (475487/1000000)⟩, ⟨249, true, (751777/1000000)⟩, ⟨245, true, (226923/500000)⟩, ⟨18, true, (64803/125000)⟩, ⟨38, true, (354193/1000000)⟩, ⟨13, true, (323283/1000000)⟩, ⟨34, true, (394277/1000000)⟩, ⟨28, true, (37809/100000)⟩, ⟨25, true, (189341/500000)⟩, ⟨24, true, (389001/1000000)⟩, ⟨128, true, (18487/25000)⟩, ⟨457, true, (155779/1000000)⟩, ⟨147, false, (269321/1000000)⟩, ⟨278, true, (129503/500000)⟩, ⟨179, true, (98029/1000000)⟩, ⟨17, true, (267489/1000000)⟩, ⟨678, false, (204637/1000000)⟩, ⟨168, false, (533123/1000000)⟩, ⟨167, false, (282573/1000000)⟩, ⟨146, false, (570007/1000000)⟩, ⟨479, true, (36053/200000)⟩, ⟨279, false, (240813/500000)⟩, ⟨27, false, (442619/1000000)⟩, ⟨368, true, (168193/1000000)⟩, ⟨378, true, (180899/1000000)⟩, ⟨678, true, (13963/100000)⟩, ⟨169, true, (20011/200000)⟩, ⟨478, true, (99501/1000000)⟩, ⟨467, true, (113271/1000000)⟩, ⟨468, true, (114101/1000000)⟩, ⟨145, true, (78061/500000)⟩, ⟨468, false, (34419/125000)⟩, ⟨29, true, (72909/500000)⟩, ⟨279, true, (73289/200000)⟩, ⟨235, true, (167331/500000)⟩, ⟨89, true, (110891/200000)⟩, ⟨58, true, (95687/200000)⟩, ⟨247, true, (205067/1000000)⟩, ⟨78, true, (31587/200000)⟩, ⟨248, true, (57913/500000)⟩, ⟨189, true, (28247/250000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (5463177659/11000000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (374897/500000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨12, false, (102835371791/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (324000163653/1375000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 36, 38, 39, 40, 42, 47, 48, 49, 52, 53, 54, 55, 56, 57, 59, 65, 66, 68, 71, 73, 79, 81, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 7, [52, 76, 14, 77, 62], ⟨489, true, (116937/1000000)⟩⟩, ⟨.polynomial 76, [98, 54, 92, 24, 64], ⟨129, true, (21147/200000)⟩⟩, ⟨.polynomial 9, [20, 76, 93, 83, 67], ⟨139, true, (2323/20000)⟩⟩, ⟨.polynomial 113, [4, 44, 87, 9, 34], ⟨246, true, (46289/250000)⟩⟩, ⟨.polynomial 100, [54, 76, 15, 44, 13], ⟨147, true, (37859/250000)⟩⟩, ⟨.polynomial 100, [14, 30, 55, 77, 16], ⟨478, false, (216709/1000000)⟩⟩, ⟨.polynomial 12, [23, 83, 55, 88, 62], ⟨48, true, (19489/125000)⟩⟩, ⟨.polynomial 13, [94, 7, 30, 89, 62], ⟨248, true, (116361/1000000)⟩⟩]
def state76 : List Endpoint := [⟨248, true, (116361/1000000)⟩, ⟨48, true, (19489/125000)⟩, ⟨478, false, (216709/1000000)⟩, ⟨147, true, (37859/250000)⟩, ⟨246, true, (46289/250000)⟩, ⟨139, true, (2323/20000)⟩, ⟨129, true, (21147/200000)⟩, ⟨489, true, (116937/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 104, [90, 13, 44, 85, 52], ⟨358, true, (183973/1000000)⟩⟩, ⟨.polynomial 14, [23, 83, 7, 85, 68], ⟨149, true, (107277/1000000)⟩⟩, ⟨.polynomial 15, [22, 9, 18, 86, 70], ⟨589, true, (70313/500000)⟩⟩, ⟨.polynomial 114, [9, 0, 19, 85, 70], ⟨189, true, (28343/250000)⟩⟩, ⟨.polynomial 16, [59, 104, 92, 34, 97, 31, 79], ⟨237, true, (75339/500000)⟩⟩, ⟨.polynomial 78, [101, 64, 97, 30, 0, 102, 83], ⟨367, true, (14201/125000)⟩⟩, ⟨.polynomial 21, [15, 65, 98, 30, 25, 103, 84], ⟨167, true, (182587/1000000)⟩⟩, ⟨.polynomial 22, [99, 63, 61, 104, 98, 66, 85], ⟨679, true, (92459/500000)⟩⟩]
def state77 : List Endpoint := [⟨679, true, (92459/500000)⟩, ⟨167, true, (182587/1000000)⟩, ⟨367, true, (14201/125000)⟩, ⟨237, true, (75339/500000)⟩, ⟨189, true, (28343/250000)⟩, ⟨589, true, (70313/500000)⟩, ⟨149, true, (107277/1000000)⟩, ⟨358, true, (183973/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 105, [95, 62, 55, 3, 13, 100, 26], ⟨369, true, (30857/250000)⟩⟩, ⟨.polynomial 25, [44, 104, 95, 40, 14, 43, 74], ⟨137, true, (123259/1000000)⟩⟩, ⟨.polynomial 106, [60, 63, 107, 32, 11, 101, 75], ⟨46, true, (115361/1000000)⟩⟩, ⟨.polynomial 80, [111, 27, 59, 64, 12, 65, 79], ⟨78, true, (161023/1000000)⟩⟩, ⟨.polynomial 28, [114, 60, 11, 112, 37, 44, 84], ⟨347, true, (20661/125000)⟩⟩, ⟨.polynomial 30, [42, 93, 106, 37, 116, 96, 79], ⟨57, true, (178059/1000000)⟩⟩, ⟨.polynomial 95, [18, 94, 63, 45, 106, 22, 52], ⟨247, true, (105509/500000)⟩⟩, ⟨.polynomial 81, [38, 95, 66, 49, 36, 63, 84], ⟨578, true, (18587/125000)⟩⟩]
def state78 : List Endpoint := [⟨578, true, (18587/125000)⟩, ⟨247, true, (105509/500000)⟩, ⟨57, true, (178059/1000000)⟩, ⟨347, true, (20661/125000)⟩, ⟨78, true, (161023/1000000)⟩, ⟨46, true, (115361/1000000)⟩, ⟨137, true, (123259/1000000)⟩, ⟨369, true, (30857/250000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 33, [14, 50, 22, 64, 38, 96, 85], ⟨789, true, (123827/1000000)⟩⟩, ⟨.polynomial 82, [122, 0, 41, 71, 45, 52, 83], ⟨79, true, (284747/1000000)⟩⟩, ⟨.polynomial 115, [119, 30, 105], ⟨13, true, (324329/1000000)⟩⟩, ⟨.polynomial 83, [120, 117, 13], ⟨37, true, (37451/125000)⟩⟩, ⟨.polynomial 37, [6, 8, 4], ⟨58, true, (243889/500000)⟩⟩, ⟨.polynomial 38, [57, 9, 101], ⟨18, true, (65189/125000)⟩⟩, ⟨.polynomial 84, [10, 4, 5], ⟨89, true, (569597/1000000)⟩⟩, ⟨.polynomial 39, [18, 116, 111], ⟨235, true, (168339/500000)⟩⟩]
def state79 : List Endpoint := [⟨235, true, (168339/500000)⟩, ⟨89, true, (569597/1000000)⟩, ⟨18, true, (65189/125000)⟩, ⟨58, true, (243889/500000)⟩, ⟨37, true, (37451/125000)⟩, ⟨13, true, (324329/1000000)⟩, ⟨79, true, (284747/1000000)⟩, ⟨789, true, (123827/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨235, true, (168339/500000)⟩, ⟨89, true, (569597/1000000)⟩, ⟨18, true, (65189/125000)⟩, ⟨58, true, (243889/500000)⟩, ⟨37, true, (37451/125000)⟩, ⟨13, true, (324329/1000000)⟩, ⟨789, true, (123827/1000000)⟩, ⟨578, true, (18587/125000)⟩, ⟨247, true, (105509/500000)⟩, ⟨57, true, (178059/1000000)⟩, ⟨347, true, (20661/125000)⟩, ⟨78, true, (161023/1000000)⟩, ⟨46, true, (115361/1000000)⟩, ⟨137, true, (123259/1000000)⟩, ⟨369, true, (30857/250000)⟩, ⟨679, true, (92459/500000)⟩, ⟨167, true, (182587/1000000)⟩, ⟨367, true, (14201/125000)⟩, ⟨189, true, (28343/250000)⟩, ⟨149, true, (107277/1000000)⟩, ⟨358, true, (183973/1000000)⟩, ⟨248, true, (116361/1000000)⟩, ⟨48, true, (19489/125000)⟩, ⟨478, false, (216709/1000000)⟩, ⟨147, true, (37859/250000)⟩, ⟨246, true, (46289/250000)⟩, ⟨139, true, (2323/20000)⟩, ⟨129, true, (21147/200000)⟩, ⟨489, true, (116937/1000000)⟩, ⟨126, true, (102081/1000000)⟩, ⟨268, true, (24461/125000)⟩, ⟨234, true, (120347/1000000)⟩, ⟨456, true, (7241/20000)⟩, ⟨127, false, (60721/125000)⟩, ⟨259, true, (459859/1000000)⟩, ⟨38, true, (354193/1000000)⟩, ⟨128, true, (18487/25000)⟩, ⟨278, true, (129503/500000)⟩, ⟨179, true, (98029/1000000)⟩, ⟨17, true, (267489/1000000)⟩, ⟨678, false, (204637/1000000)⟩, ⟨146, false, (570007/1000000)⟩, ⟨479, true, (36053/200000)⟩, ⟨279, false, (240813/500000)⟩, ⟨27, false, (442619/1000000)⟩, ⟨368, true, (168193/1000000)⟩, ⟨378, true, (180899/1000000)⟩, ⟨678, true, (13963/100000)⟩, ⟨478, true, (99501/1000000)⟩, ⟨467, true, (113271/1000000)⟩, ⟨279, true, (73289/200000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (5463177659/11000000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (374897/500000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨12, false, (102835371791/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (324000163653/1375000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 39, 42, 44, 49, 55, 58, 59, 60, 61, 64, 65, 66, 67, 68, 69, 70, 72, 73, 78, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 108, [84, 79, 14], ⟨239, true, (77357/250000)⟩⟩, ⟨.polynomial 41, [9, 51, 43], ⟨249, true, (23679/31250)⟩⟩, ⟨.polynomial 44, [31, 82, 18], ⟨127, true, (94417/250000)⟩⟩, ⟨.polynomial 97, [0, 57, 40], ⟨178, false, (2011/10000)⟩⟩, ⟨.polynomial 45, [84, 83, 19], ⟨279, true, (185459/500000)⟩⟩, ⟨.polynomial 116, [42, 0, 11], ⟨289, true, (753751/1000000)⟩⟩, ⟨.polynomial 117, [16, 80, 48], ⟨349, true, (438553/1000000)⟩⟩, ⟨.polynomial 46, [20, 53, 75], ⟨138, true, (198579/500000)⟩⟩]
def state80 : List Endpoint := [⟨138, true, (198579/500000)⟩, ⟨349, true, (438553/1000000)⟩, ⟨289, true, (753751/1000000)⟩, ⟨279, true, (185459/500000)⟩, ⟨178, false, (2011/10000)⟩, ⟨127, true, (94417/250000)⟩, ⟨249, true, (23679/31250)⟩, ⟨239, true, (77357/250000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 47, [54, 82, 14], ⟨389, true, (198863/500000)⟩⟩, ⟨.polynomial 48, [33, 58, 25], ⟨146, true, (223647/500000)⟩⟩, ⟨.polynomial 49, [26, 78, 57], ⟨168, true, (415217/1000000)⟩⟩, ⟨.polynomial 50, [58, 26, 17], ⟨689, true, (3587/8000)⟩⟩, ⟨.polynomial 52, [103, 55], ⟨29, true, (147647/1000000)⟩⟩, ⟨.polynomial 101, [53, 36], ⟨468, false, (129819/500000)⟩⟩, ⟨.polynomial 87, [46, 55], ⟨145, true, (80159/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [59, 95, 101, 107, 37, 36, 63], ⟨468, true, (7181/62500)⟩⟩]
def state81 : List Endpoint := [⟨468, true, (7181/62500)⟩, ⟨145, true, (80159/500000)⟩, ⟨468, false, (129819/500000)⟩, ⟨29, true, (147647/1000000)⟩, ⟨689, true, (3587/8000)⟩, ⟨168, true, (415217/1000000)⟩, ⟨146, true, (223647/500000)⟩, ⟨389, true, (198863/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [82, 46, 101, 108, 104, 24, 64], ⟨467, true, (114343/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [82, 93, 26, 21, 39, 95, 90], ⟨478, true, (19949/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [82, 63, 103, 107, 108, 21], ⟨56, true, (97109/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,1, true⟩, [83, 64, 104, 108, 24, 21], ⟨16, true, (2172/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [84, 65, 105, 109, 85, 40], ⟨356, false, (55207/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [85, 66, 106, 110, 108, 47, 39], ⟨169, true, (12519/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [84, 46, 61, 110, 57, 100, 14], ⟨378, true, (183479/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [85, 47, 62, 111, 108, 7, 12], ⟨678, true, (140777/1000000)⟩⟩]
def state82 : List Endpoint := [⟨678, true, (140777/1000000)⟩, ⟨378, true, (183479/1000000)⟩, ⟨169, true, (12519/125000)⟩, ⟨356, false, (55207/100000)⟩, ⟨16, true, (2172/15625)⟩, ⟨56, true, (97109/500000)⟩, ⟨478, true, (19949/200000)⟩, ⟨467, true, (114343/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [81, 14, 53, 49, 58, 96, 94], ⟨569, true, (280757/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,1, true⟩, [81, 67, 20, 33, 82, 44], ⟨147, false, (267521/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [82, 68, 21, 34, 82], ⟨479, false, (73509/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 0,2, true⟩, [81, 95, 64, 24, 94, 93], ⟨27, false, (110443/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,9, false⟩, [82, 96, 65, 25, 55, 81], ⟨279, false, (118807/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [83, 97, 66, 26, 27, 48, 57], ⟨479, true, (183837/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [1, 45, 109, 110, 38, 28], ⟨246, true, (189579/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [2, 46, 110, 111, 68, 25], ⟨268, true, (12387/62500)⟩⟩]
def state83 : List Endpoint := [⟨268, true, (12387/62500)⟩, ⟨246, true, (189579/1000000)⟩, ⟨479, true, (183837/1000000)⟩, ⟨279, false, (118807/250000)⟩, ⟨27, false, (110443/250000)⟩, ⟨479, false, (73509/250000)⟩, ⟨147, false, (267521/1000000)⟩, ⟨569, true, (280757/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 3,4, false⟩, [3, 47, 111, 112, 63, 42, 25], ⟨346, true, (191413/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,8, false⟩, [4, 48, 112, 113, 116, 10, 24], ⟨368, true, (170339/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [5, 49, 113, 114, 91, 8, 53], ⟨146, false, (112653/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [6, 50, 114, 115, 91, 8], ⟨469, false, (295333/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 1,7, false⟩, [7, 51, 115, 116, 69, 74], ⟨167, false, (276459/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 1,8, false⟩, [8, 52, 116, 117, 91, 33, 55], ⟨168, false, (105409/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,1, true⟩, [91, 26, 117, 6, 74, 65], ⟨126, true, (102431/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [92, 45, 34, 76, 132, 41, 126], ⟨17, true, (274447/1000000)⟩⟩]
def state84 : List Endpoint := [⟨17, true, (274447/1000000)⟩, ⟨126, true, (102431/1000000)⟩, ⟨168, false, (105409/200000)⟩, ⟨167, false, (276459/1000000)⟩, ⟨469, false, (295333/500000)⟩, ⟨146, false, (112653/200000)⟩, ⟨368, true, (170339/1000000)⟩, ⟨346, true, (191413/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨17, true, (274447/1000000)⟩, ⟨126, true, (102431/1000000)⟩, ⟨168, false, (105409/200000)⟩, ⟨167, false, (276459/1000000)⟩, ⟨469, false, (295333/500000)⟩, ⟨146, false, (112653/200000)⟩, ⟨368, true, (170339/1000000)⟩, ⟨346, true, (191413/1000000)⟩, ⟨268, true, (12387/62500)⟩, ⟨246, true, (189579/1000000)⟩, ⟨479, true, (183837/1000000)⟩, ⟨279, false, (118807/250000)⟩, ⟨27, false, (110443/250000)⟩, ⟨569, true, (280757/1000000)⟩, ⟨678, true, (140777/1000000)⟩, ⟨378, true, (183479/1000000)⟩, ⟨169, true, (12519/125000)⟩, ⟨356, false, (55207/100000)⟩, ⟨16, true, (2172/15625)⟩, ⟨56, true, (97109/500000)⟩, ⟨478, true, (19949/200000)⟩, ⟨467, true, (114343/1000000)⟩, ⟨468, true, (7181/62500)⟩, ⟨145, true, (80159/500000)⟩, ⟨468, false, (129819/500000)⟩, ⟨29, true, (147647/1000000)⟩, ⟨289, true, (753751/1000000)⟩, ⟨279, true, (185459/500000)⟩, ⟨127, true, (94417/250000)⟩, ⟨239, true, (77357/250000)⟩, ⟨235, true, (168339/500000)⟩, ⟨89, true, (569597/1000000)⟩, ⟨58, true, (243889/500000)⟩, ⟨789, true, (123827/1000000)⟩, ⟨578, true, (18587/125000)⟩, ⟨247, true, (105509/500000)⟩, ⟨78, true, (161023/1000000)⟩, ⟨46, true, (115361/1000000)⟩, ⟨679, true, (92459/500000)⟩, ⟨167, true, (182587/1000000)⟩, ⟨367, true, (14201/125000)⟩, ⟨189, true, (28343/250000)⟩, ⟨248, true, (116361/1000000)⟩, ⟨147, true, (37859/250000)⟩, ⟨139, true, (2323/20000)⟩, ⟨129, true, (21147/200000)⟩, ⟨456, true, (7241/20000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (5463177659/11000000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (374897/500000)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨12, false, (102835371791/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (324000163653/1375000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 34, 35, 37, 39, 40, 41, 43, 46, 47, 48, 51, 52, 55, 56, 57, 58, 61, 64, 66, 67, 72, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [17, 65, 40, 72, 44, 66, 16], ⟨179, true, (12263/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,8, false⟩, [5, 39, 11, 22, 43, 9, 27], ⟨278, true, (265217/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 4,5, false⟩, [4, 16, 66, 41, 25, 48, 71], ⟨457, true, (19807/125000)⟩⟩, ⟨.polynomial 57, [79, 17], ⟨128, true, (740627/1000000)⟩⟩, ⟨.polynomial 59, [92, 41, 13], ⟨24, true, (19897/50000)⟩⟩, ⟨.polynomial 60, [93, 24, 83], ⟨25, true, (190109/500000)⟩⟩, ⟨.polynomial 0, [94, 87, 14], ⟨28, true, (6003/15625)⟩⟩, ⟨.polynomial 61, [92, 44, 14], ⟨34, true, (199887/500000)⟩⟩]
def state85 : List Endpoint := [⟨34, true, (199887/500000)⟩, ⟨28, true, (6003/15625)⟩, ⟨25, true, (190109/500000)⟩, ⟨24, true, (19897/50000)⟩, ⟨128, true, (740627/1000000)⟩, ⟨457, true, (19807/125000)⟩, ⟨278, true, (265217/1000000)⟩, ⟨179, true, (12263/125000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 62, [93, 26, 79], ⟨13, true, (20313/62500)⟩⟩, ⟨.polynomial 63, [94, 90, 15], ⟨38, true, (356339/1000000)⟩⟩, ⟨.polynomial 64, [10, 46, 74], ⟨18, true, (52847/100000)⟩⟩, ⟨.polynomial 66, [46, 88, 8], ⟨245, true, (231237/500000)⟩⟩, ⟨.polynomial 109, [47, 40, 55], ⟨124, true, (370061/500000)⟩⟩, ⟨.polynomial 99, [48, 40, 23], ⟨249, true, (765773/1000000)⟩⟩, ⟨.polynomial 99, [66, 41, 24], ⟨247, false, (321217/1000000)⟩⟩, ⟨.polynomial 69, [93, 90, 28], ⟨259, true, (466757/1000000)⟩⟩]
def state86 : List Endpoint := [⟨259, true, (466757/1000000)⟩, ⟨247, false, (321217/1000000)⟩, ⟨249, true, (765773/1000000)⟩, ⟨124, true, (370061/500000)⟩, ⟨245, true, (231237/500000)⟩, ⟨18, true, (52847/100000)⟩, ⟨38, true, (356339/1000000)⟩, ⟨13, true, (20313/62500)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 70, [17, 92, 55], ⟨127, true, (189009/500000)⟩⟩, ⟨.polynomial 71, [67, 15, 81], ⟨127, false, (479557/1000000)⟩⟩, ⟨.polynomial 71, [68, 1, 82], ⟨278, false, (91689/250000)⟩⟩, ⟨.polynomial 110, [17, 46, 52], ⟨289, true, (379981/500000)⟩⟩, ⟨.polynomial 73, [17, 41, 85], ⟨456, true, (365799/1000000)⟩⟩, ⟨.polynomial 102, [64, 42, 60], ⟨146, true, (224183/500000)⟩⟩, ⟨.polynomial 89, [87, 56, 36], ⟨568, true, (382473/1000000)⟩⟩, ⟨.polynomial 111, [14, 104, 108, 12, 83], ⟨16, true, (140263/1000000)⟩⟩]
def state87 : List Endpoint := [⟨16, true, (140263/1000000)⟩, ⟨568, true, (382473/1000000)⟩, ⟨146, true, (224183/500000)⟩, ⟨456, true, (365799/1000000)⟩, ⟨289, true, (379981/500000)⟩, ⟨278, false, (91689/250000)⟩, ⟨127, false, (479557/1000000)⟩, ⟨127, true, (189009/500000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 112, [103, 10, 53, 66, 73], ⟨234, true, (122403/1000000)⟩⟩, ⟨.polynomial 74, [26, 23, 21, 101, 7], ⟨268, true, (100139/500000)⟩⟩, ⟨.polynomial 75, [22, 101, 71, 0, 75], ⟨126, true, (20561/200000)⟩⟩, ⟨.polynomial 118, [103, 7, 102, 25, 38], ⟨268, true, (100311/500000)⟩⟩, ⟨.polynomial 6, [15, 97, 70, 51, 82], ⟨148, true, (126791/1000000)⟩⟩, ⟨.polynomial 7, [71, 97, 15, 98, 83], ⟨489, true, (7431/62500)⟩⟩, ⟨.polynomial 76, [119, 71, 113, 26, 85], ⟨129, true, (26481/250000)⟩⟩, ⟨.polynomial 9, [22, 97, 114, 104, 88], ⟨139, true, (116397/1000000)⟩⟩]
def state88 : List Endpoint := [⟨139, true, (116397/1000000)⟩, ⟨129, true, (26481/250000)⟩, ⟨489, true, (7431/62500)⟩, ⟨148, true, (126791/1000000)⟩, ⟨268, true, (100311/500000)⟩, ⟨126, true, (20561/200000)⟩, ⟨268, true, (100139/500000)⟩, ⟨234, true, (122403/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 113, [5, 53, 108, 10, 35], ⟨246, true, (48337/250000)⟩⟩, ⟨.polynomial 119, [0, 49, 108, 11, 37], ⟨126, true, (51689/500000)⟩⟩, ⟨.polynomial 120, [121, 54, 118, 32, 19], ⟨78, true, (81711/500000)⟩⟩, ⟨.polynomial 100, [70, 99, 18, 55, 16], ⟨147, true, (39079/250000)⟩⟩, ⟨.polynomial 12, [26, 105, 68, 110, 84], ⟨48, true, (158063/1000000)⟩⟩, ⟨.polynomial 121, [116, 7, 17, 111, 84], ⟨248, true, (59227/500000)⟩⟩, ⟨.polynomial 104, [112, 15, 44, 107, 62], ⟨358, true, (49503/250000)⟩⟩, ⟨.polynomial 14, [25, 105, 8, 107, 90], ⟨149, true, (27263/250000)⟩⟩]
def state89 : List Endpoint := [⟨149, true, (27263/250000)⟩, ⟨358, true, (49503/250000)⟩, ⟨248, true, (59227/500000)⟩, ⟨48, true, (158063/1000000)⟩, ⟨147, true, (39079/250000)⟩, ⟨78, true, (81711/500000)⟩, ⟨126, true, (51689/500000)⟩, ⟨246, true, (48337/250000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨149, true, (27263/250000)⟩, ⟨358, true, (49503/250000)⟩, ⟨248, true, (59227/500000)⟩, ⟨48, true, (158063/1000000)⟩, ⟨147, true, (39079/250000)⟩, ⟨78, true, (81711/500000)⟩, ⟨126, true, (51689/500000)⟩, ⟨246, true, (48337/250000)⟩, ⟨139, true, (116397/1000000)⟩, ⟨129, true, (26481/250000)⟩, ⟨489, true, (7431/62500)⟩, ⟨148, true, (126791/1000000)⟩, ⟨268, true, (100311/500000)⟩, ⟨234, true, (122403/1000000)⟩, ⟨16, true, (140263/1000000)⟩, ⟨146, true, (224183/500000)⟩, ⟨456, true, (365799/1000000)⟩, ⟨289, true, (379981/500000)⟩, ⟨127, false, (479557/1000000)⟩, ⟨127, true, (189009/500000)⟩, ⟨259, true, (466757/1000000)⟩, ⟨249, true, (765773/1000000)⟩, ⟨245, true, (231237/500000)⟩, ⟨18, true, (52847/100000)⟩, ⟨38, true, (356339/1000000)⟩, ⟨34, true, (199887/500000)⟩, ⟨28, true, (6003/15625)⟩, ⟨25, true, (190109/500000)⟩, ⟨24, true, (19897/50000)⟩, ⟨128, true, (740627/1000000)⟩, ⟨457, true, (19807/125000)⟩, ⟨278, true, (265217/1000000)⟩, ⟨179, true, (12263/125000)⟩, ⟨17, true, (274447/1000000)⟩, ⟨168, false, (105409/200000)⟩, ⟨469, false, (295333/500000)⟩, ⟨146, false, (112653/200000)⟩, ⟨368, true, (170339/1000000)⟩, ⟨346, true, (191413/1000000)⟩, ⟨479, true, (183837/1000000)⟩, ⟨27, false, (110443/250000)⟩, ⟨678, true, (140777/1000000)⟩, ⟨378, true, (183479/1000000)⟩, ⟨169, true, (12519/125000)⟩, ⟨478, true, (19949/200000)⟩, ⟨467, true, (114343/1000000)⟩, ⟨468, true, (7181/62500)⟩, ⟨145, true, (80159/500000)⟩, ⟨29, true, (147647/1000000)⟩, ⟨279, true, (185459/500000)⟩, ⟨235, true, (168339/500000)⟩, ⟨89, true, (569597/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (855106918081/1000000000000)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨12, false, (102835371791/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (324000163653/1375000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 18, 19, 20, 22, 23, 24, 26, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 44, 45, 46, 47, 50, 52, 54, 55, 56, 60, 61, 62, 63, 65, 67, 70, 71, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 15, [20, 10, 17, 71, 56], ⟨589, true, (36009/250000)⟩⟩, ⟨.polynomial 114, [10, 0, 18, 70, 56], ⟨189, true, (115597/1000000)⟩⟩, ⟨.polynomial 16, [52, 89, 77, 30, 82, 27, 64], ⟨237, true, (2389/15625)⟩⟩, ⟨.polynomial 78, [86, 8, 82, 27, 0, 87, 68], ⟨367, true, (3603/31250)⟩⟩, ⟨.polynomial 21, [10, 9, 83, 27, 23, 88, 69], ⟨167, true, (93257/500000)⟩⟩, ⟨.polynomial 22, [84, 56, 54, 89, 83, 10, 70], ⟨679, true, (9461/50000)⟩⟩, ⟨.polynomial 106, [52, 54, 90, 27, 9, 84, 59], ⟨46, true, (117447/1000000)⟩⟩, ⟨.polynomial 80, [94, 24, 51, 55, 10, 56, 63], ⟨78, true, (6577/40000)⟩⟩]
def state90 : List Endpoint := [⟨78, true, (6577/40000)⟩, ⟨46, true, (117447/1000000)⟩, ⟨679, true, (9461/50000)⟩, ⟨167, true, (93257/500000)⟩, ⟨367, true, (3603/31250)⟩, ⟨237, true, (2389/15625)⟩, ⟨189, true, (115597/1000000)⟩, ⟨589, true, (36009/250000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 122, [40, 46, 81, 23, 16, 53, 43], ⟨137, true, (124919/1000000)⟩⟩, ⟨.polynomial 28, [98, 53, 10, 96, 33, 39, 68], ⟨347, true, (168519/1000000)⟩⟩, ⟨.polynomial 107, [32, 53, 81, 16, 30, 25, 66], ⟨156, true, (7569/25000)⟩⟩, ⟨.polynomial 30, [38, 78, 91, 34, 101, 81, 65], ⟨57, true, (35869/200000)⟩⟩, ⟨.polynomial 95, [19, 79, 57, 41, 91, 23, 46], ⟨247, true, (21717/100000)⟩⟩, ⟨.polynomial 33, [13, 44, 22, 57, 34, 80, 70], ⟨789, true, (31667/250000)⟩⟩, ⟨.polynomial 123, [61, 55, 3, 58, 30, 81, 50], ⟨578, true, (77039/500000)⟩⟩, ⟨.polynomial 82, [107, 1, 38, 64, 41, 47, 69], ⟨79, true, (146513/500000)⟩⟩]
def state91 : List Endpoint := [⟨79, true, (146513/500000)⟩, ⟨578, true, (77039/500000)⟩, ⟨789, true, (31667/250000)⟩, ⟨247, true, (21717/100000)⟩, ⟨57, true, (35869/200000)⟩, ⟨156, true, (7569/25000)⟩, ⟨347, true, (168519/1000000)⟩, ⟨137, true, (124919/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 115, [104, 30, 90], ⟨13, true, (326263/1000000)⟩⟩, ⟨.polynomial 83, [105, 102, 13], ⟨37, true, (18831/62500)⟩⟩, ⟨.polynomial 37, [6, 10, 3], ⟨58, true, (62231/125000)⟩⟩, ⟨.polynomial 38, [52, 11, 86], ⟨18, true, (16621/31250)⟩⟩, ⟨.polynomial 84, [12, 4, 6], ⟨89, true, (584119/1000000)⟩⟩, ⟨.polynomial 39, [18, 101, 96], ⟨235, true, (21181/62500)⟩⟩, ⟨.polynomial 41, [9, 78, 61], ⟨279, false, (94993/200000)⟩⟩, ⟨.polynomial 41, [10, 72, 62], ⟨249, true, (30877/40000)⟩⟩]
def state92 : List Endpoint := [⟨249, true, (30877/40000)⟩, ⟨279, false, (94993/200000)⟩, ⟨235, true, (21181/62500)⟩, ⟨89, true, (584119/1000000)⟩, ⟨18, true, (16621/31250)⟩, ⟨58, true, (62231/125000)⟩, ⟨37, true, (18831/62500)⟩, ⟨13, true, (326263/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 44, [30, 103, 19], ⟨127, true, (95723/250000)⟩⟩, ⟨.polynomial 97, [0, 56, 92], ⟨128, true, (741109/1000000)⟩⟩, ⟨.polynomial 45, [105, 104, 20], ⟨279, true, (18761/50000)⟩⟩, ⟨.polynomial 116, [58, 0, 13], ⟨289, true, (153421/200000)⟩⟩, ⟨.polynomial 124, [18, 19, 32], ⟨134, true, (224877/500000)⟩⟩, ⟨.polynomial 46, [20, 71, 96], ⟨138, true, (200699/500000)⟩⟩, ⟨.polynomial 47, [72, 103, 16], ⟨389, true, (403147/1000000)⟩⟩, ⟨.polynomial 48, [35, 76, 26], ⟨146, true, (457173/1000000)⟩⟩]
def state93 : List Endpoint := [⟨146, true, (457173/1000000)⟩, ⟨389, true, (403147/1000000)⟩, ⟨138, true, (200699/500000)⟩, ⟨134, true, (224877/500000)⟩, ⟨289, true, (153421/200000)⟩, ⟨279, true, (18761/50000)⟩, ⟨128, true, (741109/1000000)⟩, ⟨127, true, (95723/250000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨146, true, (457173/1000000)⟩, ⟨389, true, (403147/1000000)⟩, ⟨138, true, (200699/500000)⟩, ⟨134, true, (224877/500000)⟩, ⟨289, true, (153421/200000)⟩, ⟨279, true, (18761/50000)⟩, ⟨128, true, (741109/1000000)⟩, ⟨127, true, (95723/250000)⟩, ⟨249, true, (30877/40000)⟩, ⟨279, false, (94993/200000)⟩, ⟨235, true, (21181/62500)⟩, ⟨89, true, (584119/1000000)⟩, ⟨18, true, (16621/31250)⟩, ⟨58, true, (62231/125000)⟩, ⟨37, true, (18831/62500)⟩, ⟨13, true, (326263/1000000)⟩, ⟨789, true, (31667/250000)⟩, ⟨247, true, (21717/100000)⟩, ⟨57, true, (35869/200000)⟩, ⟨347, true, (168519/1000000)⟩, ⟨78, true, (6577/40000)⟩, ⟨46, true, (117447/1000000)⟩, ⟨679, true, (9461/50000)⟩, ⟨167, true, (93257/500000)⟩, ⟨367, true, (3603/31250)⟩, ⟨189, true, (115597/1000000)⟩, ⟨149, true, (27263/250000)⟩, ⟨358, true, (49503/250000)⟩, ⟨248, true, (59227/500000)⟩, ⟨48, true, (158063/1000000)⟩, ⟨147, true, (39079/250000)⟩, ⟨126, true, (51689/500000)⟩, ⟨246, true, (48337/250000)⟩, ⟨139, true, (116397/1000000)⟩, ⟨129, true, (26481/250000)⟩, ⟨489, true, (7431/62500)⟩, ⟨148, true, (126791/1000000)⟩, ⟨268, true, (100311/500000)⟩, ⟨234, true, (122403/1000000)⟩, ⟨456, true, (365799/1000000)⟩, ⟨127, false, (479557/1000000)⟩, ⟨259, true, (466757/1000000)⟩, ⟨38, true, (356339/1000000)⟩, ⟨457, true, (19807/125000)⟩, ⟨278, true, (265217/1000000)⟩, ⟨17, true, (274447/1000000)⟩, ⟨146, false, (112653/200000)⟩, ⟨368, true, (170339/1000000)⟩, ⟨479, true, (183837/1000000)⟩, ⟨27, false, (110443/250000)⟩, ⟨678, true, (140777/1000000)⟩, ⟨478, true, (19949/200000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨12, false, (102835371791/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (324000163653/1375000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 22, 24, 25, 26, 27, 28, 30, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 48, 50, 52, 56, 62, 63, 65, 68, 69, 71, 72, 73, 76, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.polynomial 49, [23, 66, 50], ⟨168, true, (420291/1000000)⟩⟩, ⟨.polynomial 50, [51, 23, 17], ⟨689, true, (91333/200000)⟩⟩, ⟨.polynomial 52, [91, 11], ⟨29, true, (18683/125000)⟩⟩, ⟨.polynomial 87, [42, 49], ⟨145, true, (164389/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 4,8, true⟩, [53, 82, 88, 94, 33, 32, 55], ⟨468, true, (2899/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [69, 42, 88, 95, 91, 22, 56], ⟨467, true, (115439/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [69, 80, 24, 20, 35, 82, 77], ⟨478, true, (3999/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [69, 54, 90, 94, 95, 20], ⟨56, true, (195873/1000000)⟩⟩]
def state94 : List Endpoint := [⟨56, true, (195873/1000000)⟩, ⟨478, true, (3999/40000)⟩, ⟨467, true, (115439/1000000)⟩, ⟨468, true, (2899/25000)⟩, ⟨145, true, (164389/1000000)⟩, ⟨29, true, (18683/125000)⟩, ⟨689, true, (91333/200000)⟩, ⟨168, true, (420291/1000000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,1, true⟩, [70, 55, 91, 95, 23, 20], ⟨16, true, (141029/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [71, 56, 92, 96, 72, 36], ⟨356, false, (549763/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [72, 57, 93, 97, 95, 43, 35], ⟨169, true, (50279/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [71, 41, 56, 97, 53, 87, 13], ⟨378, true, (23269/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [72, 42, 57, 98, 95, 7, 11], ⟨678, true, (141999/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [71, 56, 92, 30, 47, 39, 81], ⟨179, true, (98131/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [71, 14, 45, 46, 55, 84, 82], ⟨569, true, (4508/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,1, true⟩, [71, 63, 20, 32, 72, 41], ⟨147, false, (127949/500000)⟩⟩]
def state95 : List Endpoint := [⟨147, false, (127949/500000)⟩, ⟨569, true, (4508/15625)⟩, ⟨179, true, (98131/1000000)⟩, ⟨678, true, (141999/1000000)⟩, ⟨378, true, (23269/125000)⟩, ⟨169, true, (50279/500000)⟩, ⟨356, false, (549763/1000000)⟩, ⟨16, true, (141029/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [72, 64, 21, 33, 72], ⟨479, false, (141791/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,8, false⟩, [73, 65, 22, 34, 71, 53, 42], ⟨178, false, (188247/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [58, 41, 96, 49, 56, 21, 37], ⟨346, true, (195827/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 0,2, true⟩, [73, 85, 63, 26, 84, 83], ⟨27, false, (440799/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,9, false⟩, [74, 86, 64, 27, 54, 73], ⟨279, false, (46789/100000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [75, 87, 65, 28, 29, 47, 56], ⟨479, true, (37427/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [1, 44, 99, 100, 39, 30], ⟨246, true, (196597/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [2, 45, 100, 101, 67, 27], ⟨268, true, (205189/1000000)⟩⟩]
def state96 : List Endpoint := [⟨268, true, (205189/1000000)⟩, ⟨246, true, (196597/1000000)⟩, ⟨479, true, (37427/200000)⟩, ⟨279, false, (46789/100000)⟩, ⟨27, false, (440799/1000000)⟩, ⟨346, true, (195827/1000000)⟩, ⟨178, false, (188247/1000000)⟩, ⟨479, false, (141791/500000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 3,8, false⟩, [3, 46, 101, 102, 105, 12, 25], ⟨368, true, (173161/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [4, 47, 102, 103, 82, 9, 51], ⟨146, false, (555729/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [5, 48, 103, 104, 82, 9], ⟨469, false, (292057/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 1,7, false⟩, [6, 49, 104, 105, 67, 13], ⟨167, false, (53883/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 1,8, false⟩, [7, 50, 105, 106, 82, 10, 53], ⟨168, false, (20767/40000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,1, true⟩, [82, 27, 106, 5, 35, 63], ⟨126, true, (103493/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [83, 46, 35, 74, 121, 42, 115], ⟨17, true, (280989/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [21, 98, 55, 105, 64, 99, 20], ⟨179, true, (24559/250000)⟩⟩]
def state97 : List Endpoint := [⟨179, true, (24559/250000)⟩, ⟨17, true, (280989/1000000)⟩, ⟨126, true, (103493/1000000)⟩, ⟨168, false, (20767/40000)⟩, ⟨167, false, (53883/200000)⟩, ⟨469, false, (292057/500000)⟩, ⟨146, false, (555729/1000000)⟩, ⟨368, true, (173161/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def kept98 : List Endpoint := [⟨179, true, (24559/250000)⟩, ⟨17, true, (280989/1000000)⟩, ⟨126, true, (103493/1000000)⟩, ⟨168, false, (20767/40000)⟩, ⟨167, false, (53883/200000)⟩, ⟨469, false, (292057/500000)⟩, ⟨146, false, (555729/1000000)⟩, ⟨368, true, (173161/1000000)⟩, ⟨268, true, (205189/1000000)⟩, ⟨246, true, (196597/1000000)⟩, ⟨479, true, (37427/200000)⟩, ⟨27, false, (440799/1000000)⟩, ⟨346, true, (195827/1000000)⟩, ⟨569, true, (4508/15625)⟩, ⟨678, true, (141999/1000000)⟩, ⟨378, true, (23269/125000)⟩, ⟨169, true, (50279/500000)⟩, ⟨16, true, (141029/1000000)⟩, ⟨56, true, (195873/1000000)⟩, ⟨478, true, (3999/40000)⟩, ⟨467, true, (115439/1000000)⟩, ⟨468, true, (2899/25000)⟩, ⟨145, true, (164389/1000000)⟩, ⟨29, true, (18683/125000)⟩, ⟨146, true, (457173/1000000)⟩, ⟨289, true, (153421/200000)⟩, ⟨279, true, (18761/50000)⟩, ⟨235, true, (21181/62500)⟩, ⟨89, true, (584119/1000000)⟩, ⟨789, true, (31667/250000)⟩, ⟨247, true, (21717/100000)⟩, ⟨78, true, (6577/40000)⟩, ⟨46, true, (117447/1000000)⟩, ⟨679, true, (9461/50000)⟩, ⟨167, true, (93257/500000)⟩, ⟨149, true, (27263/250000)⟩, ⟨248, true, (59227/500000)⟩, ⟨147, true, (39079/250000)⟩, ⟨129, true, (26481/250000)⟩, ⟨456, true, (365799/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨12, false, (102835371791/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (324000163653/1375000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked98 : references state97 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 17, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 32, 36, 37, 42, 43, 48, 49, 52, 53, 54, 55, 58, 60, 62, 66, 71, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123] = some kept98 := by decide +kernel

def steps98 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 6,9, false⟩, [6, 34, 20, 37, 5, 16], ⟨679, false, (277591/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,8, false⟩, [6, 34, 11, 21, 37, 9, 26], ⟨278, true, (54887/200000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 4,5, false⟩, [5, 16, 56, 36, 24, 41, 61], ⟨457, true, (10087/62500)⟩⟩, ⟨.polynomial 59, [80, 35, 12], ⟨24, true, (101761/250000)⟩⟩, ⟨.polynomial 60, [81, 22, 72], ⟨25, true, (381873/1000000)⟩⟩, ⟨.polynomial 61, [80, 37, 17], ⟨34, true, (203137/500000)⟩⟩, ⟨.polynomial 62, [81, 23, 67], ⟨13, true, (327029/1000000)⟩⟩, ⟨.polynomial 63, [82, 78, 14], ⟨38, true, (359161/1000000)⟩⟩]
def state98 : List Endpoint := [⟨38, true, (359161/1000000)⟩, ⟨13, true, (327029/1000000)⟩, ⟨34, true, (203137/500000)⟩, ⟨25, true, (381873/1000000)⟩, ⟨24, true, (101761/250000)⟩, ⟨457, true, (10087/62500)⟩, ⟨278, true, (54887/200000)⟩, ⟨679, false, (277591/1000000)⟩] ++ kept98
theorem checked98 : replayWithCorners facts clauses kept98 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 64, [9, 39, 62], ⟨18, true, (269207/500000)⟩⟩, ⟨.polynomial 125, [18, 11, 33], ⟨124, true, (757263/1000000)⟩⟩, ⟨.polynomial 99, [40, 36, 20], ⟨249, true, (31181/40000)⟩⟩, ⟨.polynomial 99, [55, 37, 21], ⟨247, false, (313617/1000000)⟩⟩, ⟨.polynomial 69, [80, 77, 25], ⟨259, true, (29657/62500)⟩⟩, ⟨.polynomial 70, [15, 79, 47], ⟨127, true, (383007/1000000)⟩⟩, ⟨.polynomial 71, [0, 12, 68], ⟨128, true, (375221/500000)⟩⟩, ⟨.polynomial 71, [57, 13, 69], ⟨127, false, (470339/1000000)⟩⟩]
def state99 : List Endpoint := [⟨127, false, (470339/1000000)⟩, ⟨128, true, (375221/500000)⟩, ⟨127, true, (383007/1000000)⟩, ⟨259, true, (29657/62500)⟩, ⟨247, false, (313617/1000000)⟩, ⟨249, true, (31181/40000)⟩, ⟨124, true, (757263/1000000)⟩, ⟨18, true, (269207/500000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 71, [58, 2, 70], ⟨278, false, (361767/1000000)⟩⟩, ⟨.polynomial 110, [15, 43, 46], ⟨289, true, (776323/1000000)⟩⟩, ⟨.polynomial 73, [15, 38, 73], ⟨456, true, (369831/1000000)⟩⟩, ⟨.polynomial 102, [56, 39, 53], ⟨146, true, (458269/1000000)⟩⟩, ⟨.polynomial 126, [40, 30, 53], ⟨469, true, (245897/500000)⟩⟩, ⟨.polynomial 111, [14, 92, 96, 12, 71], ⟨16, true, (14223/100000)⟩⟩, ⟨.polynomial 91, [12, 88, 52, 24, 6], ⟨246, true, (197519/1000000)⟩⟩, ⟨.polynomial 127, [13, 88, 0, 61, 67], ⟨126, true, (104281/1000000)⟩⟩]
def state100 : List Endpoint := [⟨126, true, (104281/1000000)⟩, ⟨246, true, (197519/1000000)⟩, ⟨16, true, (14223/100000)⟩, ⟨469, true, (245897/500000)⟩, ⟨146, true, (458269/1000000)⟩, ⟨456, true, (369831/1000000)⟩, ⟨289, true, (776323/1000000)⟩, ⟨278, false, (361767/1000000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 74, [0, 22, 9, 90, 8], ⟨268, true, (20923/100000)⟩⟩, ⟨.polynomial 75, [10, 90, 63, 0, 66], ⟨126, true, (104973/1000000)⟩⟩, ⟨.polynomial 128, [22, 45, 100, 62, 14], ⟨48, true, (41221/250000)⟩⟩, ⟨.polynomial 6, [17, 86, 63, 49, 73], ⟨148, true, (65143/500000)⟩⟩, ⟨.polynomial 7, [64, 86, 17, 87, 74], ⟨489, true, (121031/1000000)⟩⟩, ⟨.polynomial 8, [107, 64, 102, 19, 77], ⟨129, true, (26863/250000)⟩⟩, ⟨.polynomial 9, [23, 86, 103, 93, 77], ⟨139, true, (58343/500000)⟩⟩, ⟨.polynomial 113, [5, 51, 97, 11, 35], ⟨246, true, (203169/1000000)⟩⟩]
def state101 : List Endpoint := [⟨246, true, (203169/1000000)⟩, ⟨139, true, (58343/500000)⟩, ⟨129, true, (26863/250000)⟩, ⟨489, true, (121031/1000000)⟩, ⟨148, true, (65143/500000)⟩, ⟨48, true, (41221/250000)⟩, ⟨126, true, (104973/1000000)⟩, ⟨268, true, (20923/100000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 119, [0, 48, 97, 12, 37], ⟨126, true, (5397/50000)⟩⟩, ⟨.polynomial 129, [99, 12, 98, 53, 32], ⟨246, true, (101719/500000)⟩⟩, ⟨.polynomial 120, [110, 53, 108, 32, 22], ⟨78, true, (2129/12500)⟩⟩, ⟨.polynomial 130, [21, 55, 101, 72, 39], ⟨247, true, (21807/100000)⟩⟩, ⟨.polynomial 100, [0, 90, 22, 55, 19], ⟨147, true, (10119/62500)⟩⟩, ⟨.polynomial 131, [35, 37, 63, 91, 21], ⟨789, true, (131511/1000000)⟩⟩, ⟨.polynomial 121, [107, 9, 20, 102, 78], ⟨248, true, (120947/1000000)⟩⟩, ⟨.polynomial 14, [28, 95, 9, 97, 82], ⟨149, true, (110963/1000000)⟩⟩]
def state102 : List Endpoint := [⟨149, true, (110963/1000000)⟩, ⟨248, true, (120947/1000000)⟩, ⟨789, true, (131511/1000000)⟩, ⟨147, true, (10119/62500)⟩, ⟨247, true, (21807/100000)⟩, ⟨78, true, (2129/12500)⟩, ⟨246, true, (101719/500000)⟩, ⟨126, true, (5397/50000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def kept103 : List Endpoint := [⟨149, true, (110963/1000000)⟩, ⟨248, true, (120947/1000000)⟩, ⟨789, true, (131511/1000000)⟩, ⟨147, true, (10119/62500)⟩, ⟨78, true, (2129/12500)⟩, ⟨246, true, (101719/500000)⟩, ⟨126, true, (5397/50000)⟩, ⟨139, true, (58343/500000)⟩, ⟨129, true, (26863/250000)⟩, ⟨489, true, (121031/1000000)⟩, ⟨148, true, (65143/500000)⟩, ⟨48, true, (41221/250000)⟩, ⟨268, true, (20923/100000)⟩, ⟨16, true, (14223/100000)⟩, ⟨146, true, (458269/1000000)⟩, ⟨456, true, (369831/1000000)⟩, ⟨289, true, (776323/1000000)⟩, ⟨127, false, (470339/1000000)⟩, ⟨128, true, (375221/500000)⟩, ⟨127, true, (383007/1000000)⟩, ⟨259, true, (29657/62500)⟩, ⟨247, false, (313617/1000000)⟩, ⟨249, true, (31181/40000)⟩, ⟨18, true, (269207/500000)⟩, ⟨38, true, (359161/1000000)⟩, ⟨34, true, (203137/500000)⟩, ⟨25, true, (381873/1000000)⟩, ⟨24, true, (101761/250000)⟩, ⟨457, true, (10087/62500)⟩, ⟨278, true, (54887/200000)⟩, ⟨179, true, (24559/250000)⟩, ⟨17, true, (280989/1000000)⟩, ⟨168, false, (20767/40000)⟩, ⟨469, false, (292057/500000)⟩, ⟨146, false, (555729/1000000)⟩, ⟨479, true, (37427/200000)⟩, ⟨27, false, (440799/1000000)⟩, ⟨346, true, (195827/1000000)⟩, ⟨378, true, (23269/125000)⟩, ⟨56, true, (195873/1000000)⟩, ⟨478, true, (3999/40000)⟩, ⟨467, true, (115439/1000000)⟩, ⟨468, true, (2899/25000)⟩, ⟨29, true, (18683/125000)⟩, ⟨279, true, (18761/50000)⟩, ⟨235, true, (21181/62500)⟩, ⟨89, true, (584119/1000000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨12, false, (102835371791/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (324000163653/1375000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked103 : references state102 [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 15, 18, 20, 21, 22, 24, 25, 26, 27, 28, 29, 31, 32, 34, 35, 36, 37, 38, 40, 41, 43, 45, 46, 50, 51, 52, 55, 58, 59, 60, 61, 63, 66, 67, 68, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept103 := by decide +kernel

def steps103 : List Step := [⟨.polynomial 15, [20, 9, 16, 64, 50], ⟨589, true, (73991/500000)⟩⟩, ⟨.polynomial 114, [9, 0, 17, 63, 50], ⟨189, true, (11851/100000)⟩⟩, ⟨.polynomial 16, [47, 82, 70, 29, 75, 27, 57], ⟨237, true, (77649/500000)⟩⟩, ⟨.polynomial 78, [79, 7, 75, 27, 0, 80, 61], ⟨367, true, (58687/500000)⟩⟩, ⟨.polynomial 21, [10, 8, 76, 27, 23, 81, 62], ⟨167, true, (9591/50000)⟩⟩, ⟨.polynomial 22, [77, 51, 49, 82, 76, 9, 63], ⟨679, true, (193629/1000000)⟩⟩, ⟨.polynomial 106, [48, 49, 83, 28, 17, 77, 53], ⟨46, true, (120051/1000000)⟩⟩, ⟨.polynomial 122, [37, 44, 73, 21, 14, 48, 40], ⟨137, true, (64479/500000)⟩⟩]
def state103 : List Endpoint := [⟨137, true, (64479/500000)⟩, ⟨46, true, (120051/1000000)⟩, ⟨679, true, (193629/1000000)⟩, ⟨167, true, (9591/50000)⟩, ⟨367, true, (58687/500000)⟩, ⟨237, true, (77649/500000)⟩, ⟨189, true, (11851/100000)⟩, ⟨589, true, (73991/500000)⟩] ++ kept103
theorem checked103 : replayWithCorners facts clauses kept103 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 30, [34, 68, 81, 31, 90, 71, 56], ⟨57, true, (22579/125000)⟩⟩, ⟨.polynomial 95, [14, 69, 50, 27, 81, 19, 41], ⟨247, true, (226641/1000000)⟩⟩, ⟨.polynomial 132, [46, 90, 31], ⟨24, false, (82677/125000)⟩⟩, ⟨.polynomial 115, [92, 24, 78], ⟨13, true, (32823/100000)⟩⟩, ⟨.polynomial 83, [93, 90, 8], ⟨37, true, (151687/500000)⟩⟩, ⟨.polynomial 38, [44, 17, 73], ⟨18, true, (544309/1000000)⟩⟩, ⟨.polynomial 41, [4, 58, 49], ⟨249, true, (197249/250000)⟩⟩, ⟨.polynomial 44, [21, 87, 10], ⟨127, true, (9819/25000)⟩⟩]
def state104 : List Endpoint := [⟨127, true, (9819/25000)⟩, ⟨249, true, (197249/250000)⟩, ⟨18, true, (544309/1000000)⟩, ⟨37, true, (151687/500000)⟩, ⟨13, true, (32823/100000)⟩, ⟨24, false, (82677/125000)⟩, ⟨247, true, (226641/1000000)⟩, ⟨57, true, (22579/125000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 97, [0, 64, 76], ⟨278, false, (176007/500000)⟩⟩, ⟨.polynomial 97, [1, 65, 46], ⟨178, false, (170579/1000000)⟩⟩, ⟨.polynomial 45, [90, 89, 12], ⟨279, true, (379629/1000000)⟩⟩, ⟨.polynomial 116, [48, 0, 21], ⟨289, true, (31423/40000)⟩⟩, ⟨.polynomial 133, [88, 16, 81], ⟨356, true, (151687/500000)⟩⟩, ⟨.polynomial 46, [13, 59, 81], ⟨138, true, (40811/100000)⟩⟩, ⟨.polynomial 48, [25, 63, 17], ⟨146, true, (469163/1000000)⟩⟩, ⟨.polynomial 87, [38, 57], ⟨145, true, (84463/500000)⟩⟩]
def state105 : List Endpoint := [⟨145, true, (84463/500000)⟩, ⟨146, true, (469163/1000000)⟩, ⟨138, true, (40811/100000)⟩, ⟨356, true, (151687/500000)⟩, ⟨289, true, (31423/40000)⟩, ⟨279, true, (379629/1000000)⟩, ⟨178, false, (170579/1000000)⟩, ⟨278, false, (176007/500000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def kept106 : List Endpoint := [⟨145, true, (84463/500000)⟩, ⟨146, true, (469163/1000000)⟩, ⟨138, true, (40811/100000)⟩, ⟨356, true, (151687/500000)⟩, ⟨289, true, (31423/40000)⟩, ⟨279, true, (379629/1000000)⟩, ⟨178, false, (170579/1000000)⟩, ⟨278, false, (176007/500000)⟩, ⟨127, true, (9819/25000)⟩, ⟨249, true, (197249/250000)⟩, ⟨18, true, (544309/1000000)⟩, ⟨37, true, (151687/500000)⟩, ⟨13, true, (32823/100000)⟩, ⟨24, false, (82677/125000)⟩, ⟨247, true, (226641/1000000)⟩, ⟨57, true, (22579/125000)⟩, ⟨46, true, (120051/1000000)⟩, ⟨679, true, (193629/1000000)⟩, ⟨167, true, (9591/50000)⟩, ⟨189, true, (11851/100000)⟩, ⟨149, true, (110963/1000000)⟩, ⟨248, true, (120947/1000000)⟩, ⟨789, true, (131511/1000000)⟩, ⟨147, true, (10119/62500)⟩, ⟨78, true, (2129/12500)⟩, ⟨246, true, (101719/500000)⟩, ⟨126, true, (5397/50000)⟩, ⟨139, true, (58343/500000)⟩, ⟨129, true, (26863/250000)⟩, ⟨489, true, (121031/1000000)⟩, ⟨48, true, (41221/250000)⟩, ⟨268, true, (20923/100000)⟩, ⟨127, false, (470339/1000000)⟩, ⟨259, true, (29657/62500)⟩, ⟨38, true, (359161/1000000)⟩, ⟨457, true, (10087/62500)⟩, ⟨278, true, (54887/200000)⟩, ⟨17, true, (280989/1000000)⟩, ⟨479, true, (37427/200000)⟩, ⟨56, true, (195873/1000000)⟩, ⟨478, true, (3999/40000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨35, false, (216853/250000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨12, false, (102835371791/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked106 : references state105 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 41, 44, 48, 52, 53, 55, 59, 63, 64, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 86, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 103, 104, 105, 106, 107, 108] = some kept106 := by decide +kernel

def steps106 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [13, 25, 16, 71, 34, 65, 60], ⟨368, true, (34973/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [52, 32, 67, 72, 69, 15, 41], ⟨467, true, (58551/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [52, 5, 41, 71, 32, 62, 58], ⟨468, true, (118141/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [53, 61, 18, 14, 33, 63, 59], ⟨478, true, (100707/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,1, true⟩, [53, 3, 70, 73, 16, 14], ⟨16, true, (35849/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [54, 4, 71, 74, 72, 32, 24], ⟨169, true, (20217/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [54, 29, 43, 74, 40, 66, 8], ⟨378, true, (47389/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [53, 42, 70, 21, 35, 27, 61], ⟨179, true, (98801/1000000)⟩⟩]
def state106 : List Endpoint := [⟨179, true, (98801/1000000)⟩, ⟨378, true, (47389/250000)⟩, ⟨169, true, (20217/200000)⟩, ⟨16, true, (35849/250000)⟩, ⟨478, true, (100707/1000000)⟩, ⟨468, true, (118141/1000000)⟩, ⟨467, true, (58551/500000)⟩, ⟨368, true, (34973/200000)⟩] ++ kept106
theorem checked106 : replayWithCorners facts clauses kept106 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [53, 9, 34, 33, 41, 63, 62], ⟨569, true, (148901/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,1, true⟩, [53, 47, 14, 23, 54, 29], ⟨147, false, (30047/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [54, 48, 15, 24, 54], ⟨479, false, (134851/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [43, 29, 73, 37, 76, 13, 4], ⟨368, true, (35493/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 0,2, true⟩, [54, 65, 48, 20, 64, 63], ⟨27, false, (87871/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,9, false⟩, [55, 66, 49, 21, 41, 54], ⟨279, false, (91317/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [56, 67, 50, 22, 23, 34, 43], ⟨479, true, (3819/20000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [1, 32, 76, 77, 29, 24], ⟨246, true, (206871/1000000)⟩⟩]
def state107 : List Endpoint := [⟨246, true, (206871/1000000)⟩, ⟨479, true, (3819/20000)⟩, ⟨279, false, (91317/200000)⟩, ⟨27, false, (87871/200000)⟩, ⟨368, true, (35493/200000)⟩, ⟨479, false, (134851/500000)⟩, ⟨147, false, (30047/125000)⟩, ⟨569, true, (148901/500000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [2, 33, 77, 78, 52, 20], ⟨268, true, (215909/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [3, 34, 78, 79, 62, 7, 37], ⟨146, false, (272149/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [4, 35, 79, 80, 62, 7], ⟨469, false, (28703/50000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 1,7, false⟩, [5, 36, 80, 81, 51, 11], ⟨167, false, (64653/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 1,8, false⟩, [6, 37, 81, 82, 62, 26, 39], ⟨168, false, (253547/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 7,8, false⟩, [7, 38, 82, 83, 28, 43], ⟨678, false, (181827/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [63, 44, 27, 58, 94, 32, 89], ⟨17, true, (72147/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 6,9, false⟩, [5, 41, 21, 46, 4, 17], ⟨679, false, (258051/1000000)⟩⟩]
def state108 : List Endpoint := [⟨679, false, (258051/1000000)⟩, ⟨17, true, (72147/250000)⟩, ⟨678, false, (181827/1000000)⟩, ⟨168, false, (253547/500000)⟩, ⟨167, false, (64653/250000)⟩, ⟨469, false, (28703/50000)⟩, ⟨146, false, (272149/500000)⟩, ⟨268, true, (215909/1000000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def kept109 : List Endpoint := [⟨679, false, (258051/1000000)⟩, ⟨17, true, (72147/250000)⟩, ⟨678, false, (181827/1000000)⟩, ⟨168, false, (253547/500000)⟩, ⟨167, false, (64653/250000)⟩, ⟨469, false, (28703/50000)⟩, ⟨268, true, (215909/1000000)⟩, ⟨246, true, (206871/1000000)⟩, ⟨479, true, (3819/20000)⟩, ⟨27, false, (87871/200000)⟩, ⟨368, true, (35493/200000)⟩, ⟨569, true, (148901/500000)⟩, ⟨179, true, (98801/1000000)⟩, ⟨169, true, (20217/200000)⟩, ⟨16, true, (35849/250000)⟩, ⟨478, true, (100707/1000000)⟩, ⟨468, true, (118141/1000000)⟩, ⟨467, true, (58551/500000)⟩, ⟨145, true, (84463/500000)⟩, ⟨289, true, (31423/40000)⟩, ⟨279, true, (379629/1000000)⟩, ⟨278, false, (176007/500000)⟩, ⟨127, true, (9819/25000)⟩, ⟨249, true, (197249/250000)⟩, ⟨679, true, (193629/1000000)⟩, ⟨167, true, (9591/50000)⟩, ⟨149, true, (110963/1000000)⟩, ⟨248, true, (120947/1000000)⟩, ⟨789, true, (131511/1000000)⟩, ⟨147, true, (10119/62500)⟩, ⟨78, true, (2129/12500)⟩, ⟨126, true, (5397/50000)⟩, ⟨129, true, (26863/250000)⟩, ⟨289, false, (218993/250000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (81297539141/125000000000)⟩, ⟨14, false, (374897/500000)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (97799962461/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked109 : references state108 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 15, 16, 18, 19, 20, 21, 22, 24, 28, 29, 31, 32, 33, 41, 42, 44, 45, 46, 47, 48, 50, 52, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 77, 78, 79, 80, 81, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept109 := by decide +kernel

def steps109 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,4, false⟩, [5, 24, 8, 17, 7, 23], ⟨247, true, (114879/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,8, false⟩, [6, 25, 9, 18, 28, 7, 20], ⟨278, true, (288111/1000000)⟩⟩, ⟨.polynomial 0, [61, 56, 8], ⟨28, true, (401909/1000000)⟩⟩, ⟨.polynomial 62, [60, 17, 50], ⟨13, true, (82349/250000)⟩⟩, ⟨.polynomial 63, [61, 58, 14], ⟨38, true, (72693/200000)⟩⟩, ⟨.polynomial 64, [6, 35, 48], ⟨18, true, (137977/250000)⟩⟩, ⟨.polynomial 109, [5, 28, 35], ⟨124, true, (392211/500000)⟩⟩, ⟨.polynomial 99, [6, 27, 15], ⟨249, true, (800337/1000000)⟩⟩]
def state109 : List Endpoint := [⟨249, true, (800337/1000000)⟩, ⟨124, true, (392211/500000)⟩, ⟨18, true, (137977/250000)⟩, ⟨38, true, (72693/200000)⟩, ⟨13, true, (82349/250000)⟩, ⟨28, true, (401909/1000000)⟩, ⟨278, true, (288111/1000000)⟩, ⟨247, true, (114879/500000)⟩] ++ kept109
theorem checked109 : replayWithCorners facts clauses kept109 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 99, [44, 28, 16], ⟨247, false, (305393/1000000)⟩⟩, ⟨.polynomial 69, [61, 59, 20], ⟨259, true, (241901/500000)⟩⟩, ⟨.polynomial 71, [32, 8, 53], ⟨128, true, (773871/1000000)⟩⟩, ⟨.polynomial 71, [45, 9, 54], ⟨127, false, (456663/1000000)⟩⟩, ⟨.polynomial 110, [10, 32, 40], ⟨289, true, (799251/1000000)⟩⟩, ⟨.polynomial 102, [42, 30, 38], ⟨146, true, (235413/500000)⟩⟩, ⟨.polynomial 126, [31, 22, 38], ⟨469, true, (501681/1000000)⟩⟩, ⟨.polynomial 91, [8, 66, 14, 46, 3], ⟨246, true, (42811/200000)⟩⟩]
def state110 : List Endpoint := [⟨246, true, (42811/200000)⟩, ⟨469, true, (501681/1000000)⟩, ⟨146, true, (235413/500000)⟩, ⟨289, true, (799251/1000000)⟩, ⟨127, false, (456663/1000000)⟩, ⟨128, true, (773871/1000000)⟩, ⟨259, true, (241901/500000)⟩, ⟨247, false, (305393/1000000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.polynomial 127, [9, 66, 0, 48, 52], ⟨126, true, (109537/1000000)⟩⟩, ⟨.polynomial 74, [0, 15, 6, 68, 5], ⟨268, true, (226707/1000000)⟩⟩, ⟨.polynomial 75, [7, 68, 50, 0, 51], ⟨126, true, (109969/1000000)⟩⟩, ⟨.polynomial 6, [12, 65, 46, 37, 57], ⟨148, true, (16917/125000)⟩⟩, ⟨.polynomial 7, [47, 65, 12, 66, 58], ⟨489, true, (124173/1000000)⟩⟩, ⟨.polynomial 8, [81, 47, 76, 14, 61], ⟨129, true, (55529/500000)⟩⟩, ⟨.polynomial 9, [18, 66, 77, 70, 61], ⟨139, true, (4681/40000)⟩⟩, ⟨.polynomial 113, [4, 40, 74, 9, 27], ⟨246, true, (219109/1000000)⟩⟩]
def state111 : List Endpoint := [⟨246, true, (219109/1000000)⟩, ⟨139, true, (4681/40000)⟩, ⟨129, true, (55529/500000)⟩, ⟨489, true, (124173/1000000)⟩, ⟨148, true, (16917/125000)⟩, ⟨126, true, (109969/1000000)⟩, ⟨268, true, (226707/1000000)⟩, ⟨126, true, (109537/1000000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def steps112 : List Step := [⟨.polynomial 119, [0, 37, 74, 10, 29], ⟨126, true, (57429/500000)⟩⟩, ⟨.polynomial 129, [76, 10, 75, 42, 25], ⟨246, true, (44601/200000)⟩⟩, ⟨.polynomial 120, [84, 41, 82, 24, 17], ⟨78, true, (8987/50000)⟩⟩, ⟨.polynomial 130, [49, 44, 78, 56, 31], ⟨247, true, (59017/250000)⟩⟩, ⟨.polynomial 100, [0, 71, 50, 43, 49], ⟨147, true, (174731/1000000)⟩⟩, ⟨.polynomial 134, [1, 41, 49, 0, 17], ⟨479, true, (19633/100000)⟩⟩, ⟨.polynomial 135, [81, 0, 50, 47, 21], ⟨679, true, (41071/200000)⟩⟩, ⟨.polynomial 131, [29, 43, 51, 74, 19], ⟨789, true, (27929/200000)⟩⟩]
def state112 : List Endpoint := [⟨789, true, (27929/200000)⟩, ⟨679, true, (41071/200000)⟩, ⟨479, true, (19633/100000)⟩, ⟨147, true, (174731/1000000)⟩, ⟨247, true, (59017/250000)⟩, ⟨78, true, (8987/50000)⟩, ⟨246, true, (44601/200000)⟩, ⟨126, true, (57429/500000)⟩] ++ state111
theorem checked112 : replayWithCorners facts clauses state111 steps112 = some state112 := by
  decide +kernel

def kept113 : List Endpoint := [⟨789, true, (27929/200000)⟩, ⟨679, true, (41071/200000)⟩, ⟨147, true, (174731/1000000)⟩, ⟨78, true, (8987/50000)⟩, ⟨246, true, (44601/200000)⟩, ⟨126, true, (57429/500000)⟩, ⟨139, true, (4681/40000)⟩, ⟨129, true, (55529/500000)⟩, ⟨489, true, (124173/1000000)⟩, ⟨148, true, (16917/125000)⟩, ⟨268, true, (226707/1000000)⟩, ⟨289, true, (799251/1000000)⟩, ⟨128, true, (773871/1000000)⟩, ⟨259, true, (241901/500000)⟩, ⟨247, false, (305393/1000000)⟩, ⟨124, true, (392211/500000)⟩, ⟨18, true, (137977/250000)⟩, ⟨38, true, (72693/200000)⟩, ⟨28, true, (401909/1000000)⟩, ⟨678, false, (181827/1000000)⟩, ⟨168, false, (253547/500000)⟩, ⟨469, false, (28703/50000)⟩, ⟨27, false, (87871/200000)⟩, ⟨478, true, (100707/1000000)⟩, ⟨468, true, (118141/1000000)⟩, ⟨467, true, (58551/500000)⟩, ⟨279, true, (379629/1000000)⟩, ⟨278, false, (176007/500000)⟩, ⟨127, true, (9819/25000)⟩, ⟨248, true, (120947/1000000)⟩, ⟨128, false, (2303877225731/2750000000000)⟩, ⟨259, false, (92923/125000)⟩, ⟨249, false, (218993/250000)⟩, ⟨124, false, (43698432521/50000000000)⟩, ⟨38, false, (1556187448169/2750000000000)⟩, ⟨28, false, (2984155427019/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked113 : references state112 [0, 1, 3, 5, 6, 7, 9, 10, 11, 12, 14, 19, 21, 22, 23, 25, 26, 27, 29, 34, 35, 37, 41, 47, 48, 49, 52, 53, 54, 59, 66, 67, 68, 69, 73, 74, 75, 76, 77, 81, 82, 83, 85, 86, 87, 88, 89, 91, 92] = some kept113 := by decide +kernel

def steps113 : List Step := [⟨.polynomial 136, [25, 0, 23, 1, 19], ⟨479, true, (203673/1000000)⟩⟩, ⟨.polynomial 137, [19, 24, 4, 30, 28], ⟨48, true, (176737/1000000)⟩⟩, ⟨.polynomial 15, [15, 10, 13, 40, 34], ⟨589, true, (30687/200000)⟩⟩, ⟨.polynomial 114, [10, 0, 14, 40, 34], ⟨189, true, (122911/1000000)⟩⟩, ⟨.polynomial 21, [9, 7, 45, 20, 32, 47, 39], ⟨167, true, (19997/100000)⟩⟩, ⟨.polynomial 138, [29, 53, 48, 20, 3, 10, 35], ⟨46, true, (62211/500000)⟩⟩, ⟨.polynomial 139, [6, 10, 17, 31, 32, 30, 27], ⟨278, true, (295413/1000000)⟩⟩, ⟨.polynomial 95, [11, 43, 32, 19, 48, 16, 27], ⟨247, true, (244427/1000000)⟩⟩]
def state113 : List Endpoint := [⟨247, true, (244427/1000000)⟩, ⟨278, true, (295413/1000000)⟩, ⟨46, true, (62211/500000)⟩, ⟨167, true, (19997/100000)⟩, ⟨189, true, (122911/1000000)⟩, ⟨589, true, (30687/200000)⟩, ⟨48, true, (176737/1000000)⟩, ⟨479, true, (203673/1000000)⟩] ++ kept113
theorem checked113 : replayWithCorners facts clauses kept113 steps113 = some state113 := by
  decide +kernel

def steps114 : List Step := [⟨.polynomial 132, [30, 53, 22], ⟨24, false, (162937/250000)⟩⟩, ⟨.polynomial 97, [39, 2, 45], ⟨127, false, (449361/1000000)⟩⟩, ⟨.polynomial 45, [51, 50, 11], ⟨279, true, (78271/200000)⟩⟩, ⟨.polynomial 48, [13, 36, 6], ⟨146, true, (491803/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [3, 16, 6, 59, 29, 54, 51], ⟨368, true, (185543/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [48, 23, 56, 60, 58, 5, 36], ⟨467, true, (30069/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [48, 1, 57, 60, 58, 20, 10], ⟨169, true, (12733/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [48, 3, 20, 19, 48], ⟨126, false, (159161/1000000)⟩⟩]
def state114 : List Endpoint := [⟨126, false, (159161/1000000)⟩, ⟨169, true, (12733/125000)⟩, ⟨467, true, (30069/250000)⟩, ⟨368, true, (185543/1000000)⟩, ⟨146, true, (491803/1000000)⟩, ⟨279, true, (78271/200000)⟩, ⟨127, false, (449361/1000000)⟩, ⟨24, false, (162937/250000)⟩] ++ state113
theorem checked114 : replayWithCorners facts clauses state113 steps114 = some state114 := by
  decide +kernel

def kept115 : List Endpoint := [⟨126, false, (159161/1000000)⟩, ⟨169, true, (12733/125000)⟩, ⟨467, true, (30069/250000)⟩, ⟨146, true, (491803/1000000)⟩, ⟨279, true, (78271/200000)⟩, ⟨127, false, (449361/1000000)⟩, ⟨247, true, (244427/1000000)⟩, ⟨479, true, (203673/1000000)⟩, ⟨147, true, (174731/1000000)⟩, ⟨126, true, (57429/500000)⟩, ⟨249, false, (218993/250000)⟩, ⟨267, true, (93/1000)⟩]
theorem retainChecked115 : references state114 [0, 1, 2, 4, 5, 6, 8, 15, 18, 21, 48, 57] = some kept115 := by decide +kernel

def steps115 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,4, true⟩, [10, 7, 4, 6, 10], ⟨247, false, (17559/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,6, false⟩, [11, 8, 5, 7, 1, 4, 2], ⟨167, true, (204503/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,7, true⟩, [7, 0, 13, 11, 1, 10], ⟨467, false, (28707/250000)⟩⟩]
def state115 : List Endpoint := [⟨467, false, (28707/250000)⟩, ⟨167, true, (204503/1000000)⟩, ⟨247, false, (17559/62500)⟩] ++ kept115
theorem checked115 : replayWithCorners facts clauses kept115 steps115 = some state115 := by
  decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : False := by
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
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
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
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hkept98 := retain_endpoints hstate97 retainChecked98
  have hstate98 := replayWithCorners_sound hs hx hr hkept98 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hkept103 := retain_endpoints hstate102 retainChecked103
  have hstate103 := replayWithCorners_sound hs hx hr hkept103 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hkept106 := retain_endpoints hstate105 retainChecked106
  have hstate106 := replayWithCorners_sound hs hx hr hkept106 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hkept109 := retain_endpoints hstate108 retainChecked109
  have hstate109 := replayWithCorners_sound hs hx hr hkept109 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hstate112 := replayWithCorners_sound hs hx hr hstate111 checked112
  have hkept113 := retain_endpoints hstate112 retainChecked113
  have hstate113 := replayWithCorners_sound hs hx hr hkept113 checked113
  have hstate114 := replayWithCorners_sound hs hx hr hstate113 checked114
  have hkept115 := retain_endpoints hstate114 retainChecked115
  have hstate115 := replayWithCorners_sound hs hx hr hkept115 checked115
  exact false_of_endpoints (index := areaIndex (4,6,7))
    (l := 5) (u := 0) (low := (30069/250000)) (high := (28707/250000))
    hstate115 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : False := by
  have hbox := BoundsRpppmp.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rpppmpppp
